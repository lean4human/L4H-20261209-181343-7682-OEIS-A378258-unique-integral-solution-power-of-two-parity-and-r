import Mathlib

-- Composition of formal power series, `(f ∘ g)(x) = f(g(x))` (note.tex, Section 1:
-- "$(f\circ g)(x)=f(g(x))$"; every inner series there has zero degree-0 coefficient).
-- For `g` with zero degree-0 coefficient, `[x^n] f(g) = ∑_{k ≤ n} [x^k] f · [x^n] g^k`.
noncomputable def hannaComp {R : Type*} [CommRing R] (f g : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (g ^ k)

-- System (system) of note.tex: `A = B + 5A^2`, `B ∘ (A - A^2) = x`, `A = x + O(x^2)`,
-- with `A, B ∈ ℚ[[x]]`.
def hannaSystem (A B : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
  A = B + 5 * A ^ 2 ∧ hannaComp B (A - A ^ 2) = PowerSeries.X

def wishpool_target_prop : Prop :=
  (∃ A B : PowerSeries ℚ, hannaSystem A B) ∧
  (∀ A B A' B' : PowerSeries ℚ, hannaSystem A B → hannaSystem A' B' → A = A') ∧
  ∀ A B : PowerSeries ℚ, hannaSystem A B →
    ∃ a : ℕ → ℤ, (∀ n : ℕ, PowerSeries.coeff n A = (a n : ℚ)) ∧
      (∀ n : ℕ, 1 ≤ n → (Odd (a n) ↔ ∃ j : ℕ, n = 2 ^ j)) ∧
      (∀ n : ℕ, 2 ≤ n → Even n →
        (3 : ℤ) ∣ a n ∧
        ((∃ j : ℕ, n = 2 ^ j) → a n % 6 = 3) ∧
        ((¬ ∃ j : ℕ, n = 2 ^ j) → a n % 6 = 0)) ∧
      (∀ n : ℕ, 1 < n → a n % 6 ≠ 1 ∧ a n % 6 ≠ 5)
