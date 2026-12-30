module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Tactic.Push

@[expose] public section

open Finset

namespace Balance

variable {O I C : Type*} [Fintype O] [Fintype I] [DecidableEq C]

/-- Earlier occurrences of a color, with repetition. -/
def count (f : O → C) (c : C) : ℕ := #{z | f z = c}

/-- Each old value bars exactly one occurrence of its own color. Different
old values are assigned different slots. Only a heavy color may force a
slot to give up its preferred color. -/
theorem assign (old : O → C) (pref : I → C) (b : ℕ)
    (h : Fintype.card O ≤ Fintype.card I)
    (cap : ∀ c, count pref c ≤ b) :
    ∃ f : O → I, Function.Injective f ∧
      ∀ z, count old (old z) + b ≤ Fintype.card I → pref (f z) ≠ old z := by
  classical
  let t (z : O) := univ.filter fun i =>
    count old (old z) + b ≤ Fintype.card I → pref i ≠ old z
  suffices ∀ s : Finset O, #s ≤ #(s.biUnion t) by
    obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp this
    exact ⟨f,hf,fun z => (mem_filter.mp (ht z)).2⟩
  intro s
  by_cases all : ∀ i, i ∈ s.biUnion t
  · exact (card_le_univ s).trans (h.trans (by
      rw [show s.biUnion t = univ from eq_univ_of_forall all,card_univ]))
  push Not at all
  obtain ⟨i, hi⟩ := all
  have aux (z : O) (hz : z ∈ s) :
      count old (old z) + b ≤ Fintype.card I ∧ pref i = old z := by
    have no : i ∉ t z := fun hz' => hi (mem_biUnion.mpr ⟨z,hz,hz'⟩)
    simpa [t] using no
  rcases s.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · simp
  have incl : #s ≤ count old (old z) := by
    refine card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (aux w hw).2.symm.trans (aux z hz).2
  have cover : univ ⊆ s.biUnion t ∪ univ.filter (fun j => pref j = old z) := by
    intro j _
    by_cases e : pref j = old z
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,fun _ => e⟩⟩)
  have key : Fintype.card I ≤ #(s.biUnion t) + count pref (old z) := by
    rw [← card_univ]
    exact (card_le_card cover).trans (card_union_le _ _)
  have := cap (old z)
  have := (aux z hz).1
  omega

/-- In a parent of size 35, a threshold of at least 17 admits at most
one color over threshold. -/
theorem unique_heavy (old : O → C) (h : Fintype.card O ≤ 35)
    (c d : C) (hc : 17 < count old c) (hd : 17 < count old d) : c = d := by
  classical
  by_contra ne
  have dis : Disjoint (univ.filter fun x => old x = c) (univ.filter fun x => old x = d) := by
    simp only [disjoint_left, mem_filter]
    grind
  have aux : count old c + count old d ≤ 35 := by
    unfold count
    rw [← card_union_of_disjoint dis]
    exact (card_le_univ _).trans h
  omega

/-- With distinct forbidden slots, the new values of one color and all
the old values of that color fit together into the slots. -/
theorem capacity (old : O → C) (f : O → I) (hf : Function.Injective f)
    (used : Finset I) (c : C) (avoid : ∀ z, old z = c → f z ∉ used) :
    count old c + #used ≤ Fintype.card I := by
  classical
  let w := univ.filter fun z => old z = c
  have h : Disjoint (w.image f) used := by
    rw [disjoint_left]
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact avoid z (mem_filter.mp hz).2
  simpa [card_union_of_disjoint h, card_image_of_injective _ hf, w, count] using
    (card_le_univ (w.image f ∪ used))

end Balance
