import Std

/-!
Quarter-grid bin stretching. All sizes and capacities are in quarters.
A state records the multiplicities of loads 0 through 5. The choice among
bins of equal load has no effect on this state.
-/
namespace QuarterOrders

abbrev Item (x : Nat) := 1 ≤ x ∧ x ≤ 4
abbrev Order := List Nat

def weight (x : Nat) := if 3 ≤ x then 2 else x / 2

def total (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + total f xs

abbrev Packing (m : Nat) (xs : List Nat) (bins : List (List Nat)) :=
  (∀ x ∈ xs, Item x) ∧ bins.length = m ∧
  (∀ b ∈ bins, total id b ≤ 4) ∧ bins.flatten.Perm xs

def Offline (m : Nat) (xs : List Nat) := ∃ bins, Packing m xs bins

private theorem permTotal {a b : List Nat} (p : a.Perm b) (f : Nat → Nat) :
    total f a = total f b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap => simp only [total]; omega
  | trans _ _ h g => exact h.trans g

private theorem appendTotal (f : Nat → Nat) (a b : List Nat) :
    total f (a ++ b) = total f a + total f b := by
  induction a with
  | nil => simp [total]
  | cons _ _ ih => simp [total, ih, Nat.add_assoc]

private theorem binCost (b : List Nat) : 3 * total weight b ≤ 2 * total id b := by
  induction b with
  | nil => simp [total]
  | cons x _ ih =>
    simp only [total, id_eq]
    have h : 3 * weight x ≤ 2 * x := by unfold weight; split <;> omega
    omega

private theorem budgets {m : Nat} {xs : List Nat} (h : Offline m xs) :
    (∀ x ∈ xs, Item x) ∧ total id xs ≤ 4 * m ∧ total weight xs ≤ 2 * m := by
  obtain ⟨bs, sizes, rfl, cap, p⟩ := h
  refine ⟨sizes, ?_⟩
  rw [← permTotal p, ← permTotal p]
  clear sizes p
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [List.flatten_cons, List.length_cons, appendTotal]
    have hb := cap b (by simp)
    have hw := binCost b
    have ht := ih (fun y hy => cap y (by simp [hy]))
    omega

structure State where
  z : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

def empty (m : Nat) : State := ⟨m, 0, 0, 0, 0, 0⟩

def State.count (s : State) : Nat → Nat
  | 0 => s.z
  | 1 => s.a
  | 2 => s.b
  | 3 => s.c
  | 4 => s.d
  | 5 => s.e
  | _ => 0

def State.bins (s : State) := s.z + s.a + s.b + s.c + s.d + s.e
def State.volume (s : State) := s.a + 2*s.b + 3*s.c + 4*s.d + 5*s.e

def State.move (s : State) (h x : Nat) : State :=
  let atLoad := fun i => s.count i - (if h = i then 1 else 0) + (if h + x = i then 1 else 0)
  ⟨atLoad 0, atLoad 1, atLoad 2, atLoad 3, atLoad 4, atLoad 5⟩

def pick (s : State) (x : Nat) : Order → Option Nat
  | [] => none
  | h :: o => if 0 < s.count h ∧ h + x ≤ 5 then some h else pick s x o

def run (o : Order) (s : State) : List Nat → Option State
  | [] => some s
  | x :: xs => (pick s x o).bind fun h => run o (s.move h x) xs

def Works (m : Nat) (o : Order) :=
  ∀ xs, Offline m xs → (run o (empty m) xs).isSome = true

abbrev Winner (o : Order) :=
  o = [3,4,2,0,1] ∨ o = [4,2,3,0,1] ∨ o = [4,3,2,0,1]

/- A current 2 is unique and excludes 3. In the absence of a 5, when
there is a zero or at least two threes, charge one unit for a 2 and two
for each 3 or 4. There can be a discount of one only if a 3 or 4 exists. -/
private def Inv (s : State) (w : Nat) :=
  s.b ≤ 1 ∧ (s.b = 0 ∨ s.c = 0) ∧
  (s.e = 0 → (0 < s.z ∨ 2 ≤ s.c) →
    (s.b + 2*(s.c + s.d) ≤ w + 1 ∧ (s.c + s.d = 0 → s.b ≤ w)))

private def Allowed (s : State) (x h : Nat) :=
  0 < s.count h ∧ h + x ≤ 5 ∧
  (h ≤ 1 → (s.b = 0 ∨ 4 ≤ x) ∧ (s.c = 0 ∨ 3 ≤ x)) ∧
  (h = 1 → s.z = 0) ∧ (h = 2 → s.d = 0 ∨ 2 ≤ x)

private theorem hasRoom (s : State) (x w : Nat) (hx : Item x) (hi : Inv s w)
    (n : s.bins = 4) (v : s.volume + x ≤ 16) (k : w + weight x ≤ 8) :
    (0 < s.z ∧ 0+x ≤ 5) ∨ (0 < s.a ∧ 1+x ≤ 5) ∨ (0 < s.b ∧ 2+x ≤ 5) ∨
    (0 < s.c ∧ 3+x ≤ 5) ∨ (0 < s.d ∧ 4+x ≤ 5) := by
  unfold State.bins at n
  unfold State.volume at v
  unfold Inv at hi
  unfold Item at hx
  unfold weight at k
  split at k <;> omega

private theorem canPick (o : Order) (ho : Winner o) (s : State) (x w : Nat)
    (hx : Item x) (hi : Inv s w) (n : s.bins = 4)
    (v : s.volume + x ≤ 16) (k : w + weight x ≤ 8) :
    ∃ h, pick s x o = some h ∧ Allowed s x h := by
  have room := hasRoom s x w hx hi n v k
  clear n v k hi
  unfold Item at hx
  rcases ho with rfl | rfl | rfl <;> simp only [pick, State.count]
  all_goals
    repeat' first | split | (refine ⟨_, rfl, ?_⟩; simp only [Allowed, State.count]; omega)
    all_goals omega

set_option maxHeartbeats 1200000 in
private theorem advance (s : State) (x w h : Nat) (hx : Item x) (hi : Inv s w)
    (ha : Allowed s x h) :
    (s.move h x).bins = s.bins ∧ (s.move h x).volume = s.volume + x ∧
    Inv (s.move h x) (w + weight x) := by
  unfold Allowed at ha
  unfold Item at hx
  unfold Inv at hi
  have hh : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
  have xx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl <;>
    rcases xx with rfl | rfl | rfl | rfl <;>
    simp [State.count, State.bins, State.volume, State.move, Inv, weight] at ha ⊢ <;>
    omega

private theorem runs (o : Order) (ho : Winner o) (s : State) (w : Nat) (xs : List Nat)
    (sizes : ∀ x ∈ xs, Item x) (hi : Inv s w) (n : s.bins = 4)
    (v : s.volume + total id xs ≤ 16) (k : w + total weight xs ≤ 8) :
    (run o s xs).isSome = true := by
  induction xs generalizing s w with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, id_eq] at v k
    have hx := sizes x (by simp)
    obtain ⟨h, hp, ha⟩ := canPick o ho s x w hx hi n (by omega) (by omega)
    obtain ⟨nn, vv, next⟩ := advance s x w h hx hi ha
    simp only [run, hp, Option.bind_some]
    exact ih _ _ (fun y hy => sizes y (by simp [hy])) next (nn.trans n) (by omega) (by omega)

theorem sufficient (o : Order) (ho : Winner o) : Works 4 o := by
  intro xs legal
  obtain ⟨sizes, v, k⟩ := budgets legal
  exact runs o ho (empty 4) 0 xs sizes (by simp [Inv, empty]) rfl
    (by simpa [State.volume, empty] using v) (by simpa using k)

/- Obstructions. If the short prefix always starts its next step with
an empty bin available, extra empty bins do not change the chosen loads. -/

def State.more (s : State) (n : Nat) : State := { s with z := s.z + n }

private theorem samePick (o : Order) (s : State) (x n : Nat) (hz : 0 < s.z) :
    pick (s.more n) x o = pick s x o := by
  induction o with
  | nil => rfl
  | cons h o ih =>
    have hcount : 0 < (s.more n).count h ↔ 0 < s.count h := by
      cases h with
      | zero => simp [State.count, State.more]; omega
      | succ h =>
        match h with
        | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
    simp only [pick, hcount, ih]

private theorem sameMove (s : State) (x h n : Nat) (hz : 0 < s.z) :
    (s.more n).move h x = (s.move h x).more n := by
  simp [State.move, State.more, State.count]
  split <;> omega

private theorem picked {o : Order} {s : State} {x h : Nat} (hp : pick s x o = some h) :
    0 < s.count h ∧ h + x ≤ 5 := by
  induction o with
  | nil => simp [pick] at hp
  | cons i o ih =>
    rw [pick] at hp
    split at hp
    · cases hp
      assumption
    · exact ih hp

def State.slots (s : State) (x : Nat) :=
  s.z + s.a + (if x = 3 then s.b else 0)

private theorem loseSlot (o : Order) (s : State) (x h : Nat) (hx : x = 3 ∨ x = 4)
    (hp : pick s x o = some h) :
    (s.move h x).slots x + 1 = s.slots x := by
  have hh := picked hp
  have lim : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases hx with rfl | rfl <;> rcases lim with rfl | rfl | rfl <;>
    simp [State.count, State.move, State.slots] at hh ⊢ <;> omega

private theorem flood (o : Order) (s : State) (x k : Nat) (hx : x = 3 ∨ x = 4)
    (hk : s.slots x < k) : run o s (List.replicate k x) = none := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ, run]
    cases hp : pick s x o with
    | none => rfl
    | some h =>
      have l := loseSlot o s x h hx hp
      exact ih _ (by omega)

/-- Check a finite prefix followed by k copies of size x. -/
def blocked (o : Order) (x k : Nat) (s : State) : List Nat → Bool
  | [] => decide (s.slots x < k)
  | y :: ys =>
    decide (0 < s.z) &&
    match pick s y o with
    | none => false
    | some h => blocked o x k (s.move h y) ys

theorem blocked_sound (o : Order) (x k : Nat) (s : State) (p : List Nat) (n : Nat)
    (hx : x = 3 ∨ x = 4) (cert : blocked o x k s p = true) :
    run o (s.more n) (p ++ List.replicate (k+n) x) = none := by
  induction p generalizing s with
  | nil =>
    simp only [blocked, decide_eq_true_eq] at cert
    apply flood _ _ _ _ hx
    simp only [State.slots, State.more] at cert ⊢
    omega
  | cons y p ih =>
    simp only [blocked, Bool.and_eq_true, decide_eq_true_eq] at cert
    rw [List.cons_append, run, samePick _ _ _ _ cert.1]
    cases hp : pick s y o with
    | none => rfl
    | some h =>
      rw [Option.bind_some, sameMove _ _ _ _ cert.1]
      apply ih
      simpa [hp] using cert.2

private theorem extra {m : Nat} {xs : List Nat} {y : Nat} (p : Offline m xs)
    (hy : Item y) : Offline (m+1) (xs ++ [y]) := by
  obtain ⟨bs, sz, len, cap, perm⟩ := p
  refine ⟨bs ++ [[y]], ?_, by simp [len], ?_, ?_⟩
  · intro x h
    rcases List.mem_append.mp h with hh | hh
    · exact sz x hh
    · rw [List.eq_of_mem_singleton hh]
      exact hy
  · intro b h
    rcases List.mem_append.mp h with hh | hh
    · exact cap b hh
    · rw [List.eq_of_mem_singleton hh]
      simpa [total] using hy.2
  · simpa using perm.append_right [y]

private theorem moreOffline {m k x : Nat} {p : List Nat}
    (h : Offline m (p ++ List.replicate k x)) (hx : Item x) (n : Nat) :
    Offline (m+n) (p ++ List.replicate (k+n) x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hs := extra ih hx
    rw [List.append_assoc, ← List.replicate_succ'] at hs
    exact hs

private theorem excluded {m k x : Nat} {p : List Nat} {o : Order}
    (cert : blocked o x k (empty m) p = true) (hx : x = 3 ∨ x = 4)
    (legal : Offline m (p ++ List.replicate k x)) (n : Nat) : ¬ Works (m+n) o := by
  intro ok
  have h := ok _ (moreOffline legal (by unfold Item; omega) n)
  have nope := blocked_sound o x k (empty m) p n hx cert
  change run o (empty (m+n)) _ = none at nope
  rw [nope] at h
  contradiction

private def enumerate : Nat → Order → List Order
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun h => (enumerate n (xs.erase h)).map (h :: ·)

private theorem covered {o xs : Order} (hp : o.Perm xs) :
    o ∈ enumerate o.length xs := by
  induction o generalizing xs with
  | nil => simp [enumerate]
  | cons x o ih =>
    obtain ⟨hx, ht⟩ := List.cons_perm_iff_perm_erase.mp hp
    exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨o, ih ht, rfl⟩⟩

private abbrev Witness (o : Order) :=
  blocked o 4 3 (empty 4) [2,2] = true ∨
  blocked o 3 4 (empty 4) [1,1,1] = true ∨
  blocked o 4 2 (empty 4) [2,1,3,2] = true ∨
  blocked o 3 3 (empty 4) [2,1,1,2,1] = true

set_option maxHeartbeats 1500000 in
private theorem census :
    ∀ o ∈ enumerate 5 [0,1,2,3,4], Winner o ∨ Witness o := by decide +kernel

private theorem candidates {o : Order} (hp : o.Perm [0,1,2,3,4]) (n : Nat)
    (ok : Works (4+n) o) : Winner o := by
  have mem := covered hp
  rw [hp.length_eq] at mem
  rcases census o mem with yes | a | b | c | d
  · exact yes
  · exact (excluded a (by decide) ⟨[[2,2],[4],[4],[4]], by decide +kernel⟩ n ok).elim
  · exact (excluded b (by decide) ⟨[[1,3],[1,3],[1,3],[3]], by decide +kernel⟩ n ok).elim
  · exact (excluded c (by decide) ⟨[[2,2],[1,3],[4],[4]], by decide +kernel⟩ n ok).elim
  · exact (excluded d (by decide) ⟨[[2,2],[1,3],[1,3],[1,3]], by decide +kernel⟩ n ok).elim

theorem four (o : Order) (hp : o.Perm [0,1,2,3,4]) : Works 4 o ↔ Winner o :=
  ⟨candidates hp 0, sufficient o⟩

theorem fiveOrMore (m : Nat) (hm : 5 ≤ m) (o : Order) (hp : o.Perm [0,1,2,3,4]) :
    ¬ Works m o := by
  intro ok
  have hw := candidates hp (m-4) (by rwa [show 4 + (m-4) = m by omega])
  have cert : blocked o 3 4 (empty 5) [2,1,1,1,2,1] = true := by
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  exact excluded cert (by decide)
    ⟨[[2,2],[1,3],[1,3],[1,3],[1,3]], by decide +kernel⟩ (m-5)
    (by rwa [show 5 + (m-5) = m by omega])

#print axioms sufficient
#print axioms blocked_sound
#print axioms four
#print axioms fiveOrMore

/- Arbitrary deterministic policies. The input to a policy is the current
item followed by the previous items in reverse order. Its output is the
load chosen before placing this item. Load 5 cannot be used by a positive item. -/
abbrev Policy := List Nat → Nat

def within (cap : Nat) (f : Policy) (seen : List Nat) (s : State) : List Nat → Option State
  | [] => some s
  | x :: xs =>
    let h := f (x :: seen)
    if h < cap ∧ 0 < s.count h ∧ h+x ≤ cap then
      within cap f (x :: seen) (s.move h x) xs
    else none

abbrev perfect := within 4

/-- Replay the past to turn a fixed ranking into a policy on histories. -/
def byOrder (o : Order) : Policy
  | [] => 0
  | x :: seen =>
    ((run o (empty 4) seen.reverse).bind fun s => pick s x o).getD 0

private theorem runAppend (o : Order) (s : State) (xs ys : List Nat) :
    run o s (xs ++ ys) = (run o s xs).bind (fun t => run o t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run]
    cases pick s x o with
    | none => rfl
    | some h => exact ih _

private theorem replay (o : Order) (seen xs : List Nat) (s t : State)
    (past : run o (empty 4) seen.reverse = some s) (future : run o s xs = some t)
    (sz : ∀ x ∈ xs, Item x) : within 5 (byOrder o) seen s xs = some t := by
  induction xs generalizing seen s with
  | nil => exact future
  | cons x xs ih =>
    rw [run] at future
    cases hp : pick s x o with
    | none => simp [hp] at future
    | some h =>
      rw [hp, Option.bind_some] at future
      have chosen : byOrder o (x :: seen) = h := by simp [byOrder, past, hp]
      have pos := sz x (by simp)
      have ok := picked hp
      have hlt : h < 5 := by unfold Item at pos; omega
      simp only [within, chosen, if_pos (And.intro hlt ok)]
      apply ih _ _ _ future (fun y hy => sz y (by simp [hy]))
      rw [List.reverse_cons, runAppend, past, Option.bind_some, run, hp]
      rfl

theorem upper : ∃ f : Policy, ∀ xs, Offline 4 xs →
    (within 5 f [] (empty 4) xs).isSome = true := by
  refine ⟨byOrder [3,4,2,0,1], ?_⟩
  intro xs legal
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (sufficient [3,4,2,0,1] (Or.inl rfl) xs legal)
  exact Option.isSome_iff_exists.mpr ⟨t, replay _ [] xs _ t rfl ht (budgets legal).1⟩

private theorem splitPlay (f : Policy) (seen : List Nat) (s : State) (p q : List Nat) :
    perfect f seen s (p ++ q) =
    (perfect f seen s p).bind (fun t => perfect f (p.reverse ++ seen) t q) := by
  induction p generalizing s seen with
  | nil => rfl
  | cons x p ih =>
    simp only [List.cons_append, perfect, within, List.reverse_cons, List.append_assoc]
    split
    · apply ih
    · rfl

private def outcomes (s : State) : List Nat → List State
  | [] => [s]
  | x :: xs => (List.range 4).flatMap fun h =>
    if 0 < s.count h ∧ h+x ≤ 4 then outcomes (s.move h x) xs else []

private theorem complete (f : Policy) (seen : List Nat) (s : State) (xs : List Nat)
    (t : State) (hp : perfect f seen s xs = some t) : t ∈ outcomes s xs := by
  induction xs generalizing s seen with
  | nil => simp only [perfect, within, Option.some.injEq] at hp; simp [outcomes, hp]
  | cons x xs ih =>
    simp only [perfect, within] at hp
    split at hp
    · rename_i ok
      rw [outcomes]
      apply List.mem_flatMap.mpr
      refine ⟨f (x :: seen), List.mem_range.mpr ok.1, ?_⟩
      rw [if_pos ok.2]
      exact ih _ _ hp
    · contradiction

private def pre := [1,1,1,1]
private def tails := [[3,3,3,3], [4,3,3,2], [4,4,2,2]]
private def starts := none :: (outcomes (empty 4) pre).map some

private def fails (s : Option State) (q : List Nat) : Bool :=
  match s with
  | none => true
  | some v => (outcomes v q).isEmpty

private theorem startMem (f : Policy) : perfect f [] (empty 4) pre ∈ starts := by
  cases h : perfect f [] (empty 4) pre with
  | none => exact List.mem_cons_self
  | some v =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, complete _ _ _ _ _ h, rfl⟩)

private theorem forced (f : Policy) (q : List Nat)
    (no : fails (perfect f [] (empty 4) pre) q = true) :
    perfect f [] (empty 4) (pre ++ q) = none := by
  rw [splitPlay]
  cases h : perfect f [] (empty 4) pre with
  | none => rfl
  | some v =>
    rw [Option.bind_some]
    cases ht : perfect f (pre.reverse ++ []) v q with
    | none => rfl
    | some t =>
      have mem := complete _ _ _ _ _ ht
      simp [fails, h] at no
      simp [no] at mem

set_option maxHeartbeats 1500000 in
private theorem obstacle : ∀ a ∈ starts, ∀ b ∈ starts,
    ∃ q ∈ tails, fails a q = true ∧ fails b q = true := by decide +kernel

private theorem tailLegal (q : List Nat) (hq : q ∈ tails) :
    Offline 4 (pre ++ q) ∧ (pre ++ q).length = 8 ∧ total id (pre ++ q) = 16 := by
  simp [tails] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨⟨[[1,3],[1,3],[1,3],[1,3]], by decide +kernel⟩, rfl, rfl⟩
  · exact ⟨⟨[[4],[1,3],[1,3],[1,1,2]], by decide +kernel⟩, rfl, rfl⟩
  · exact ⟨⟨[[4],[4],[1,1,2],[1,1,2]], by decide +kernel⟩, rfl, rfl⟩

/-- One legal stream defeats both policies, with the choice of stream
made before the draw. Taking f = g gives the deterministic lower bound. -/
theorem twoPolicies (f g : Policy) :
    ∃ xs, Offline 4 xs ∧ xs.length = 8 ∧ total id xs = 16 ∧
      perfect f [] (empty 4) xs = none ∧ perfect g [] (empty 4) xs = none := by
  obtain ⟨q, hq, hf, hg⟩ := obstacle _ (startMem f) _ (startMem g)
  obtain ⟨legal, len, vol⟩ := tailLegal q hq
  exact ⟨pre ++ q, legal, len, vol, forced f q hf, forced g q hg⟩

#print axioms upper
#print axioms twoPolicies

end QuarterOrders
