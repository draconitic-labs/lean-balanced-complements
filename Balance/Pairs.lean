module

public import Balance.Count
public import Balance.Cover

@[expose] public section

open Finset

namespace Balance

/-- Stage parameters and indices in old residue classes. The two numbering
functions need be injective only on their respective old residue classes. -/
structure Grids where
  p : ℕ → ℕ
  q : ℕ → ℕ
  cop : ∀ k, Nat.Coprime (p k) (q k)
  grow : Growth (fun k => p k * q k)
  aRes : ℕ → ℕ → ℕ
  bRes : ℕ → ℕ → ℕ
  baseB : ℕ → ℕ
  valB : ℕ → ℕ → ℕ
  oldA : ℕ → Set ℕ
  oldB : ℕ → Set ℕ
  rankA : ℕ → ℕ → Fin 35
  rankB : ℕ → ℕ → Fin 35
  uniqA : ∀ k a c, a ∈ oldA k → c ∈ oldA k → a ≡ c [MOD q k] →
    rankA k a = rankA k c → a = c
  uniqB : ∀ k b d, b ∈ oldB k → d ∈ oldB k → b ≡ d [MOD p k] →
    rankB k b = rankB k d → b = d

namespace Grids

variable (g : Grids)

def P (k : ℕ) := g.p k * g.q k

/-- Pair data from a stage. A mixed pair uses a column below three
when the first summand is the later one. On the diagonal, y is the
original grid index of the second summand. -/
def Loc (a b : ℕ) (z : Tag) : Prop :=
  let k := z.k
  if z.mixed then
    z.col < 5 ∧ 3*g.P k ≤ 4*(a+b) ∧ a+b < 42*g.P k ∧
    if z.col < 3 then
      a ≡ g.aRes k z.col [MOD g.p k] ∧ b ∈ g.oldB k ∧ z.band = (g.rankB k b).val
    else
      b ≡ g.bRes k (z.col-3) [MOD g.q k] ∧ a ∈ g.oldA k ∧ z.band = (g.rankA k a).val
  else
    z.col < 3 ∧ a ≡ g.aRes k z.col [MOD g.p k] ∧
    ∃ y < 35*g.p k, b = g.valB k y ∧ b ≡ g.baseB k + g.q k*y [MOD g.p k] ∧
      z.band = y / g.p k ∧ 3*g.P k + 2*(g.q k*y) ≤ 2*(a+b) ∧ a+b < 37*g.P k + g.q k*y

theorem valid {a b : ℕ} {z : Tag} (h : g.Loc a b z) :
    Valid g.P (a+b) z := by
  simp only [Loc] at h
  unfold Valid
  by_cases hm : z.mixed = true
  · simp only [hm,↓reduceIte] at h ⊢
    obtain ⟨c,l,u,h⟩ := h
    refine ⟨?_,c,l,u⟩
    split at h
    · rw [h.2.2]
      exact Fin.isLt _
    · rw [h.2.2]
      exact Fin.isLt _
  · simp only [hm] at h ⊢
    obtain ⟨c,_,y,yy,_,_,e,lo,hi⟩ := h
    have pos := g.grow.pos z.k
    have pp : 0 < g.p z.k := by
      by_contra! h
      simp [show g.p z.k = 0 by omega] at pos
    have pq : 0 < g.q z.k := by
      by_contra! h
      simp [show g.q z.k = 0 by omega] at pos
    have hl := Nat.mul_le_mul_left (g.q z.k) (Nat.div_mul_le_self y (g.p z.k))
    have hu := Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_succ_self (y / g.p z.k))) pq
    rw [e]
    refine ⟨(Nat.div_lt_iff_lt_mul pp).mpr yy,c,?_,?_⟩ <;>
      unfold P at * <;> nlinarith

theorem unique {a b c d : ℕ} {z : Tag} (ab : g.Loc a b z) (cd : g.Loc c d z)
    (eq : a+b = c+d) : a = c ∧ b = d := by
  have mod (m : ℕ) : a+b ≡ c+d [MOD m] := by rw [eq]
  simp only [Loc] at ab cd
  split_ifs at ab cd
  · obtain ⟨_,_,_,ha,hb,hx⟩ := ab
    obtain ⟨_,_,_,hc,hd,hy⟩ := cd
    have h := g.uniqB z.k b d hb hd
      ((ha.trans hc.symm).add_left_cancel (mod _)) (Fin.ext (hx.symm.trans hy))
    omega
  · obtain ⟨_,_,_,hb,ha,hx⟩ := ab
    obtain ⟨_,_,_,hd,hc,hy⟩ := cd
    have h := g.uniqA z.k a c ha hc
      ((hb.trans hd.symm).add_right_cancel (mod _)) (Fin.ext (hx.symm.trans hy))
    omega
  · obtain ⟨_,ha,y,_,eb,hb,hx,_⟩ := ab
    obtain ⟨_,hc,w,_,ed,hd,hy,_⟩ := cd
    have t := (ha.trans hc.symm).add_left_cancel (mod _)
    have u := (hb.symm.trans (t.trans hd)).add_left_cancel' (g.baseB z.k)
    have r : y % g.p z.k = w % g.p z.k :=
      Nat.ModEq.cancel_left_of_coprime (g.cop z.k) u
    have ey : y = w := by
      have m := Nat.mod_add_div y (g.p z.k)
      rw [r,hx.symm.trans hy,Nat.mod_add_div] at m
      exact m.symm
    rw [ey] at eb
    omega

/-- The numerical bound for any finite family of distinct summand pairs
admitting the indicated stage descriptions. -/
theorem pair_bound (s : Finset (ℕ × ℕ)) (n : ℕ)
    (hs : ∀ x ∈ s, x.1 + x.2 = n)
    (hl : ∀ x ∈ s, ∃ z, g.Loc x.1 x.2 z) : #s ≤ 470 := by
  classical
  have hh : ∀ x : ℕ × ℕ, ∃ z, x ∈ s → g.Loc x.1 x.2 z := by
    intro x
    by_cases h : x ∈ s
    · obtain ⟨z,hz⟩ := hl x h
      exact ⟨z,fun _ => hz⟩
    · exact ⟨⟨true,0,0,0⟩,fun u => (h u).elim⟩
  choose f hf using hh
  refine cap g.P n g.grow s f ?_ ?_
  · intro x hx
    rw [← hs x hx]
    exact g.valid (hf x hx)
  · intro x hx y hy e
    obtain ⟨l,r⟩ := g.unique (e ▸ hf x hx : g.Loc x.1 x.2 (f y)) (hf y hy)
      ((hs x hx).trans (hs y hy).symm)
    exact Prod.ext l r

end Grids
end Balance
