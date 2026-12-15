import Target

theorem Traces.parity {n : ℕ} (A B C : Finset (Fin n))
    (ha : Even (C ∩ A).card) (hb : Even (C ∩ B).card) :
    Even (C ∩ ((A ∪ B) \ (A ∩ B))).card := by
  have he : C ∩ ((A ∪ B) \ (A ∩ B)) =
      ((C ∩ A) ∪ (C ∩ B)) \ ((C ∩ A) ∩ (C ∩ B)) := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [he, Nat.even_iff]
  have h₁ := Finset.card_union_add_card_inter (C ∩ A) (C ∩ B)
  have h₂ := Finset.card_sdiff_add_card_eq_card
    (show (C ∩ A) ∩ (C ∩ B) ⊆ (C ∩ A) ∪ (C ∩ B) from
      fun _ hy => Finset.mem_union.mpr (.inl (Finset.mem_inter.mp hy).1))
  rw [Nat.even_iff] at ha hb
  omega

theorem Traces.recover {n : ℕ} {P Q : Finset (Fin n)} {x : Fin n}
    (hp : Even P.card) (hq : Even Q.card) (he : P.erase x = Q.erase x) :
    x ∈ P ↔ x ∈ Q := by
  rw [Nat.even_iff] at hp hq
  have h := congrArg Finset.card he
  constructor
  · intro hx
    by_contra hy
    rw [Finset.erase_eq_of_notMem hy] at h
    have := Finset.card_erase_add_one hx
    omega
  · intro hy
    by_contra hx
    rw [Finset.erase_eq_of_notMem hx] at h
    have := Finset.card_erase_add_one hy
    omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n F S evenF distinguishes minimal A ha B hb eq
  let D := (A ∪ B) \ (A ∩ B)
  have sub : D ⊆ S := by
    intro y hy
    by_contra hys
    have h := Finset.ext_iff.mp eq y
    simp [hys] at h
    simp only [D, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hy
    tauto
  have parity : ∀ C ∈ F, Even (C ∩ D).card :=
    fun C hc => Traces.parity A B C (evenF C hc A ha) (evenF C hc B hb)
  apply distinguishes A ha B hb
  ext x
  by_cases hx : x ∈ D
  · exfalso
    apply minimal x (sub hx)
    intro C hc E he same
    apply distinguishes C hc E he
    have erased : (C ∩ D).erase x = (E ∩ D).erase x := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_inter]
      have hy := Finset.ext_iff.mp same y
      simp only [Finset.mem_inter, Finset.mem_erase] at hy
      by_cases hd : y ∈ D
      · have hs := sub hd
        tauto
      · tauto
    have atX := Traces.recover (parity C hc) (parity E he) erased
    simp only [Finset.mem_inter, hx, and_true] at atX
    ext y
    by_cases hy : y = x
    · simp [hy, atX]
    · have h := Finset.ext_iff.mp same y
      simp only [Finset.mem_inter, Finset.mem_erase] at h ⊢
      tauto
  · simp only [D, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hx
    simp only [Finset.mem_inter]
    tauto
