module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.ByContra

@[expose] public section

open Finset

namespace Balance

/-- The displacement budget at the smallest scale and above. -/
theorem budget {p q : ℕ} (hq : 27 ≤ q) (lp : q ≤ p) (up : p ≤ 2*q) :
    4*(2*p+2*q+2)^2 ≤ 75*(p*q) := by
  have h : p*p + 2*q*q ≤ 3*p*q := by
    have x := congrArg (fun w => w*p) (Nat.sub_add_cancel lp)
    have y := congrArg (fun w => w*q) (Nat.sub_add_cancel lp)
    nlinarith [Nat.mul_le_mul_left (p-q) up]
  have t : 32*(p+q)+16 ≤ 3*p*q := by
    nlinarith [Nat.mul_le_mul_left p hq, Nat.mul_le_mul_right q (show 27 ≤ p by omega)]
  nlinarith

/-- The order matching y ↦ floor(qy/p) costs less than p in the
downward direction. The two possible translations on each side fit
in the remaining budget. -/
theorem displacement {a b p q x y u v s t joint : ℕ}
    (hq : 27 ≤ q) (lp : q ≤ p) (up : p ≤ 2*q)
    (base : 4*joint = 3*(p*q))
    (hu : u < 2) (hv : v < 3) (hs : s < 3) (ht : t < 2)
    (lx : p*x ≤ q*y) (hx : q*y < p*x+p)
    (ea : a = joint + 2*(p-q) + u + p*x + 2*q*s)
    (eb : b = joint + v + q*y + 3*p*t) :
    (a-b)^2 ≤ 25*b ∧ (b-a)^2 ≤ 25*a := by
  have as' := Nat.mul_le_mul_left (2*q) (show s ≤ 2 by omega)
  have bt := Nat.mul_le_mul_left (3*p) (show t ≤ 1 by omega)
  have h := budget hq lp up
  have l := Nat.pow_le_pow_left (show a-b ≤ 2*p+2*q+2 by omega) 2
  have r := Nat.pow_le_pow_left (show b-a ≤ 2*p+2*q+2 by omega) 2
  omega

theorem crosses {f : ℕ → ℕ} (hf : Function.Injective f) (n : ℕ) :
    ∃ i ≤ n, n ≤ f i := by
  by_contra! h
  have b : #(range (n+1)) ≤ #(range n) :=
    card_le_card_of_injOn f (fun i hi => mem_range.mpr (h i (by
      have := mem_range.mp hi
      omega))) hf.injOn
  simp at b

theorem ordered {a b : ℕ → ℕ} (ha : Monotone a) (hb : Monotone b)
    (f : ℕ → ℕ) (hf : Function.Injective f)
    (h : ∀ i, (a (f i) - b i)^2 ≤ 25 * b i) (n : ℕ) :
    (a n - b n)^2 ≤ 25 * b n := by
  obtain ⟨i,l,r⟩ := crosses hf n
  have lt := ha r
  have rt := hb l
  exact (Nat.pow_le_pow_left (show a n - b n ≤ a (f i) - b i by omega) 2).trans
    ((h i).trans (Nat.mul_le_mul_left _ (hb l)))

/-- Squared error bound for the increasing enumerations, given any
matching with that bound. -/
theorem sorting {a b : ℕ → ℕ} (ha : Monotone a) (hb : Monotone b)
    (e : ℕ ≃ ℕ)
    (h : ∀ i, (a i - b (e i))^2 ≤ 25 * b (e i) ∧ (b (e i) - a i)^2 ≤ 25 * a i)
    (n : ℕ) :
    (a n - b n)^2 ≤ 25 * b n ∧ (b n - a n)^2 ≤ 25 * a n := by
  refine ⟨ordered ha hb e.symm e.symm.injective ?_ n,
    ordered hb ha e e.injective (fun i => (h i).2) n⟩
  intro i
  simpa only [e.apply_symm_apply] using (h (e.symm i)).1

end Balance
