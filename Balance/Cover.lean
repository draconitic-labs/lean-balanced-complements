module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Balance

/-- Four consecutive translates fit in the two grids. The right endpoint
of the interval is open. -/
theorem window {p q n : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q)
    (lo : 4 * (p*q) ≤ n) (hi : n < 66 * (p*q)) :
    ∃ x y : ℕ, x + 3*q < 35*q ∧ 3*p ≤ y ∧ y < 35*p ∧ p*x + q*y = n := by
  obtain ⟨x,hx,he⟩ := Nat.exists_mul_mod_eq_of_coprime n h hq.ne'
  have px : p*x < p*q := Nat.mul_lt_mul_of_pos_left hx hp
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' (show p*x ≤ n by omega)).mp
    (show p*x ≡ n [MOD q] from he)
  have e : p*x + q*y = n := by omega
  have ylo : 3*p ≤ y := by
    apply le_of_mul_le_mul_left _ hq
    nlinarith
  have yhi : y < 66*p := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
    nlinarith [Nat.zero_le (p*x)]
  by_cases hy' : y < 35*p
  · exact ⟨x,y,by omega,ylo,hy',e⟩
  let t := y / p - 34
  have ht : 34 + t = y / p := by
    have := (Nat.le_div_iff_mul_le hp).mpr (show 35*p ≤ y by omega)
    unfold t
    omega
  have t32 : t < 32 := by
    have := (Nat.div_lt_iff_lt_mul hp).mpr yhi
    omega
  have prod := Nat.mul_le_mul_left q (show t ≤ 31 by omega)
  have er : y % p + p * (34 + t) = y := by rw [ht, Nat.mod_add_div]
  have hr := Nat.mod_lt y hp
  refine ⟨x+q*t,y%p+34*p,by omega,by omega,by omega,?_⟩
  calc
    _ = p*x + q*(y%p + p*(34+t)) := by ring
    _ = n := by rw [er,e]

/-- The three-way refinement can block at most one congruence class
modulo three. The two-way refinement can block at most one parity. -/
theorem four (A B : ℕ → Prop)
    (ha : ∀ i j, i % 3 ≠ j % 3 → A i ∨ A j)
    (hb : ∀ i j, i < 4 → j < 4 → i % 2 ≠ j % 2 → B i ∨ B j) :
    ∃ i < 4, A i ∧ B i := by
  by_cases he : B 0 ∧ B 2
  · rcases ha 0 2 (by decide) with h | h
    · exact ⟨0,by decide,h,he.1⟩
    · exact ⟨2,by decide,h,he.2⟩
  have f (i : ℕ) (lt : i < 4) (hi : i % 2 = 1) : B i := by
    by_contra hn
    exact he ⟨(hb 0 i (by decide) lt (by omega)).resolve_right hn,
      (hb 2 i (by decide) lt (by omega)).resolve_right hn⟩
  rcases ha 1 3 (by decide) with h | h
  · exact ⟨1,by decide,h,f 1 (by decide) rfl⟩
  · exact ⟨3,by decide,h,f 3 (by decide) rfl⟩

/-- Effective coverage under the safe-translate conditions. -/
theorem cover {p q n : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q)
    (lo : 4 * (p*q) ≤ n) (hi : n < 66 * (p*q)) (A B : ℕ → Prop)
    (a : ∀ x i j, i % 3 ≠ j % 3 → A (x+q*i) ∨ A (x+q*j))
    (b : ∀ y i j, i % 2 ≠ j % 2 → B (y+p*i) ∨ B (y+p*j)) :
    ∃ x y : ℕ, x < 35*q ∧ y < 35*p ∧ p*x + q*y = n ∧ A x ∧ B y := by
  obtain ⟨x,y,hx,yl,yh,he⟩ := window hp hq h lo hi
  let r := y - 3*p
  have re : y = r + 3*p := by unfold r; omega
  have hb (i j : ℕ) (li : i < 4) (lj : j < 4) (hij : i%2 ≠ j%2) :
      B (r+p*(3-i)) ∨ B (r+p*(3-j)) := by
    exact b r (3-i) (3-j) (by omega)
  obtain ⟨i,lt,ha,hc⟩ := four (fun i => A (x+q*i))
    (fun i => B (r+p*(3-i))) (a x) hb
  have qi := Nat.mul_le_mul_left q (show i ≤ 3 by omega)
  have pi := Nat.mul_le_mul_left p (show 3-i ≤ 3 by omega)
  have e : p*i + p*(3-i) = 3*p := by
    rw [← Nat.mul_add,show i + (3-i) = 3 by omega,Nat.mul_comm]
  refine ⟨x+q*i,r+p*(3-i),by omega,by omega,?_,ha,hc⟩
  calc
    _ = p*x + q*(r+(p*i+p*(3-i))) := by ring
    _ = n := by rw [e,← re,he]

end Balance
