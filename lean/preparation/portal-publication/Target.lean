import Mathlib

def eventownFamily {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, Even (A ∩ B).card

def distinguishesEventown {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∩ S = B ∩ S → A = B

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (S : Finset (Fin n)),
    eventownFamily F → distinguishesEventown F S →
    (∀ x ∈ S, ¬ distinguishesEventown F (S.erase x)) →
    distinguishesEventown F Sᶜ
