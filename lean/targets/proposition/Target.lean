import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

/-- Edges of the simplex, written with their smaller endpoint first. -/
abbrev BardakovSimplex.Edge (d : ℕ) := {e : Fin (d + 1) × Fin (d + 1) // e.1 < e.2}

/-- The edge in slot `i` at vertex `v`, ordering the other endpoints increasingly. -/
def BardakovSimplex.incident {d : ℕ} (v : Fin (d + 1)) (i : Fin d) :
    BardakovSimplex.Edge d :=
  if h : i.val < v.val then
    ⟨(i.castSucc, v), h⟩
  else
    ⟨(v, i.succ), by
      change v.val < i.val + 1
      omega⟩

/-- Act on the edges incident to one vertex and leave the other edges fixed. -/
def BardakovSimplex.act {d : ℕ} {X : Type*}
    (R : (Fin d → X) → Fin d → X) (v : Fin (d + 1))
    (x : BardakovSimplex.Edge d → X) (e : BardakovSimplex.Edge d) : X :=
  let a := e.val.1
  let b := e.val.2
  if v = a then
    R (fun i => x (BardakovSimplex.incident v i)) ⟨b.val - 1, by
      have hab := e.property
      change a.val < b.val at hab
      omega⟩
  else if v = b then
    R (fun i => x (BardakovSimplex.incident v i)) ⟨a.val, by
      have hab := e.property
      change a.val < b.val at hab
      omega⟩
  else
    x e

/-- The two compositions of all vertex actions in opposite orders agree. -/
def BardakovSimplex.IsSolution {d : ℕ} {X : Type*}
    (R : (Fin d → X) → Fin d → X) : Prop :=
  ∀ x : BardakovSimplex.Edge d → X,
    (List.finRange (d + 1)).foldl (fun y v => BardakovSimplex.act R v y) x =
      (List.finRange (d + 1)).foldr (BardakovSimplex.act R) x

/-- An affine coordinate map is a scalar matrix plus a translation vector. -/
def BardakovSimplex.IsAffine {d : ℕ} {K : Type*} [CommRing K]
    (A : (Fin d → K) → Fin d → K) : Prop :=
  ∃ (M : Fin d → Fin d → K) (c : Fin d → K),
    ∀ x i, A x i = (∑ j, M i j * x j) + c i

/-- The shared coordinate is computed using the first output of `B`. -/
def BardakovSimplex.oneAmalgam {n m : ℕ} {X : Type*}
    (A : (Fin (n + 1) → X) → Fin (n + 1) → X)
    (B : (Fin (1 + m) → X) → Fin (1 + m) → X)
    (x : Fin (n + (1 + m)) → X) : Fin (n + (1 + m)) → X :=
  Fin.addCases
    (fun i => A (fun j => x ⟨j.val, by omega⟩) i.castSucc)
    (fun i => B (fun j => x (Fin.natAdd n j)) i)

/-- Bardakov et al., arXiv:2206.08906v1, Question 4.17(1) for `k = 1`. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [CommRing K] (n m : ℕ), 0 < n → 0 < m →
    ∀ (A : (Fin (n + 1) → K) → Fin (n + 1) → K)
      (B : (Fin (1 + m) → K) → Fin (1 + m) → K) (h : K → K),
      (∀ x, A x (Fin.last n) = h (x (Fin.last n))) →
      (∀ x, B x (Fin.castAdd m (0 : Fin 1)) = h (x (Fin.castAdd m (0 : Fin 1)))) →
      BardakovSimplex.IsAffine A → BardakovSimplex.IsAffine B →
      BardakovSimplex.IsSolution A → BardakovSimplex.IsSolution B →
      BardakovSimplex.IsSolution (BardakovSimplex.oneAmalgam A B)
