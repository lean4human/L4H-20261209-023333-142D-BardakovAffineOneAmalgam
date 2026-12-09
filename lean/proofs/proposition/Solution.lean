import Target
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

private def leftMap (x : Fin 2 → ℚ) (i : Fin 2) : ℚ :=
  if i = 0 then x i + 1 else x i

private def rightMap (x : Fin 2 → ℚ) (i : Fin 2) : ℚ :=
  if i = 0 then x i else - x i

private theorem leftAffine : BardakovSimplex.IsAffine leftMap := by
  refine ⟨fun i j => if i = j then 1 else 0, fun i => if i = 0 then 1 else 0, ?_⟩
  intro x i
  fin_cases i <;> simp [leftMap]

private theorem rightAffine : BardakovSimplex.IsAffine rightMap := by
  refine ⟨fun i j => if i = j then (if i = 0 then 1 else -1) else 0, fun _ => 0, ?_⟩
  intro x i
  fin_cases i <;> simp [rightMap]

private theorem leftSolution : BardakovSimplex.IsSolution leftMap := by
  intro x
  funext e
  obtain ⟨⟨a, b⟩, hab⟩ := e
  fin_cases a <;> fin_cases b <;> first | rfl | simp at hab

private theorem rightSolution : BardakovSimplex.IsSolution rightMap := by
  intro x
  funext e
  obtain ⟨⟨a, b⟩, hab⟩ := e
  fin_cases a <;> fin_cases b <;> first | rfl | simp at hab

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have solution := h ℚ 1 1 (by decide) (by decide) leftMap rightMap id
    (by intro x; rfl) (by intro x; rfl) leftAffine rightAffine leftSolution rightSolution
  have equality := congrFun (solution (fun _ => 0))
    (⟨(0, 3), by decide⟩ : BardakovSimplex.Edge 3)
  change (-(0 : ℚ) + 1) = -((0 : ℚ) + 1) at equality
  norm_num at equality
