module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.ByContra

@[expose] public section

open Finset

namespace Balance

/-- A label on one summand pair. For a same-stage pair the band is
floor(y/p). For a mixed pair it numbers an old occurrence in a residue. -/
structure Tag where
  mixed : Bool
  k : ℕ
  col : ℕ
  band : ℕ

variable (P : ℕ → ℕ) (n : ℕ)

structure Growth : Prop where
  pos : ∀ i, 0 < P i
  one : ∀ i j, i < j → 6 * P i ≤ P j
  two : ∀ i j, i + 2 ≤ j → 72 * P i ≤ P j

def Valid (a : Tag) : Prop :=
  a.band < 35 ∧
  if a.mixed then
    a.col < 5 ∧ 3 * P a.k ≤ 4*n ∧ n < 42 * P a.k
  else
    a.col < 3 ∧ (2*a.band + 3)*P a.k ≤ 2*n ∧ n < (a.band + 38)*P a.k

def code (r : ℕ) (a : Tag) : ℕ :=
  if a.mixed then 120 + 175 * (a.k % 2) + 35*a.col + a.band
  else 40*a.col + a.band + if a.k = r then 5 else 0

theorem code_bound (r : ℕ) (a : Tag) (ha : Valid P n a) : code r a < 470 := by
  unfold Valid at ha
  unfold code
  split_ifs at * <;> omega

theorem adjacent (hg : Growth P) (a b : Tag) (ha : Valid P n a) (hb : Valid P n b)
    (h : a.mixed = b.mixed) : b.k ≤ a.k + 1 := by
  by_contra! lt
  have hg' := hg.two a.k b.k lt
  unfold Valid at ha hb
  rw [h] at ha
  split_ifs at ha hb
  · omega
  · have la := Nat.mul_le_mul_right (P a.k) (show a.band + 38 ≤ 72 by omega)
    have lb := Nat.mul_le_mul_right (P b.k) (show 3 ≤ 2*b.band + 3 by omega)
    omega

/-- A later diagonal cannot use a band five or more rows above that
of an earlier diagonal. -/
theorem cross (hg : Growth P) (a b : Tag) (ha : Valid P n a) (hb : Valid P n b)
    (d : a.mixed = false) (e : b.mixed = false) (lt : a.k < b.k) :
    b.band < a.band + 5 := by
  simp only [Valid,d,e,Bool.false_eq_true,↓reduceIte] at ha hb
  by_contra! he
  have h := Nat.mul_le_mul (show 2*a.band + 13 ≤ 2*b.band + 3 by omega)
    (hg.one _ _ lt)
  have p := hg.pos a.k
  nlinarith [Nat.zero_le (a.band * P a.k)]

theorem code_inj (hg : Growth P) (r : ℕ) (a b : Tag)
    (ha : Valid P n a) (hb : Valid P n b)
    (ar : a.mixed = false → r ≤ a.k ∧ a.k ≤ r + 1)
    (br : b.mixed = false → r ≤ b.k ∧ b.k ≤ r + 1)
    (eq : code r a = code r b) : a = b := by
  have adj := adjacent P n hg a b ha hb
  have adj' := adjacent P n hg b a hb ha
  have ab := cross P n hg a b ha hb
  have ba := cross P n hg b a hb ha
  rcases a with ⟨ma,i,c,u⟩
  rcases b with ⟨mb,j,d,v⟩
  cases ma <;> cases mb <;>
    simp [Valid,code] at * <;> (try split_ifs at *) <;> omega

/-- At most 120 same-stage representations and 350 mixed representations. -/
theorem cap {α : Type*} (hg : Growth P) (s : Finset α) (t : α → Tag)
    (hv : ∀ x ∈ s, Valid P n (t x))
    (ht : Set.InjOn t (s : Set α)) : #s ≤ 470 := by
  classical
  let D := s.filter (fun x => (t x).mixed = false)
  obtain ⟨r,hr⟩ : ∃ r : ℕ, ∀ x ∈ s, (t x).mixed = false →
      r ≤ (t x).k ∧ (t x).k ≤ r+1 := by
    by_cases h : D.Nonempty
    · obtain ⟨x,hx,hk⟩ := D.exists_min_image (fun x => (t x).k) h
      obtain ⟨mx,dx⟩ := mem_filter.mp hx
      exact ⟨(t x).k, fun y hy dy => ⟨hk y (mem_filter.mpr ⟨hy,dy⟩),
        adjacent P n hg _ _ (hv x mx) (hv y hy) (dx.trans dy.symm)⟩⟩
    exact ⟨0,fun x hx dx => False.elim (h ⟨x,mem_filter.mpr ⟨hx,dx⟩⟩)⟩
  rw [← card_range 470]
  refine card_le_card_of_injOn (fun x => code r (t x)) ?_ ?_
  · exact fun x hx => mem_range.mpr (code_bound P n r _ (hv x hx))
  · exact fun x hx y hy h => ht hx hy
      (code_inj P n hg r _ _ (hv x hx) (hv y hy) (hr x hx) (hr y hy) h)

end Balance
