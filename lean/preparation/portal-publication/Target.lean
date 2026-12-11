import Mathlib

open scoped BigOperators
open Matrix MatrixOrder ComplexOrder

def wishpool_target_prop : Prop :=
  let arithmeticCorrelation :=
    fun (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        (rho : Matrix (a × b) (a × b) ℂ) =>
      let marginalA : Matrix a a ℂ := Matrix.of (fun i j => ∑ k : b, rho (i, k) (j, k))
      let marginalB : Matrix b b ℂ := Matrix.of (fun k l => ∑ i : a, rho (i, k) (i, l))
      sSup {r : ℝ | ∃ (X : Matrix a a ℂ) (Y : Matrix b b ℂ),
        X.IsHermitian ∧ Y.IsHermitian ∧
        (marginalA * X).trace = 0 ∧ (marginalB * Y).trace = 0 ∧
        (Xᴴ * ((1 / 2 : ℂ) • (marginalA * X + X * marginalA))).trace = 1 ∧
        (Yᴴ * ((1 / 2 : ℂ) • (marginalB * Y + Y * marginalB))).trace = 1 ∧
        r = ‖(Matrix.kroneckerMap (· * ·) X Yᴴ * rho).trace‖}
  ∃ (dA dB : ℕ) (rho : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
    rho.PosSemidef ∧ rho.trace = 1 ∧
    arithmeticCorrelation (Fin dA) (Fin dB) rho < 1 ∧
    Filter.Tendsto
      (fun n : ℕ =>
        let rhoPower : Matrix ((Fin n → Fin dA) × (Fin n → Fin dB))
            ((Fin n → Fin dA) × (Fin n → Fin dB)) ℂ :=
          Matrix.of (fun i j => ∏ t : Fin n, rho (i.1 t, i.2 t) (j.1 t, j.2 t))
        arithmeticCorrelation (Fin n → Fin dA) (Fin n → Fin dB) rhoPower)
      Filter.atTop (nhds (1 : ℝ))
