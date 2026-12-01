/-
Copyright (c) 2026 Example Maintainer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Open Math OS
-/
module
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Isometries determined by pullback inner products

Two linear maps with the same pullback inner product have the same kernel, and the map between
their ranges induced by `S x ↦ T x` is a linear isometric equivalence. This is the isometric
form of the first isomorphism theorem and the range-level basis for Gram rigidity.

The construction follows the range-isometry approach discussed in mathlib4 pull request
[#40567](https://github.com/leanprover-community/mathlib4/pull/40567).
-/

public section

namespace LinearMap

open scoped InnerProductSpace

variable {𝕜 M E F : Type*} [RCLike 𝕜]
  [AddCommGroup M] [Module 𝕜 M]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Linear maps with equal pullback inner products have equal kernels. -/
theorem ker_eq_of_inner_eq (S : M →ₗ[𝕜] E) (T : M →ₗ[𝕜] F)
    (h : ∀ x y, ⟪S x, S y⟫_𝕜 = ⟪T x, T y⟫_𝕜) : ker S = ker T := by
  ext x
  simp only [mem_ker]
  constructor <;> intro hx
  · rw [← inner_self_eq_zero (𝕜 := 𝕜), ← h, hx, inner_zero_left]
  · rw [← inner_self_eq_zero (𝕜 := 𝕜), h, hx, inner_zero_left]

/-- The isometric first isomorphism theorem: linear maps with equal pullback inner products
have canonically isometric ranges, under the correspondence `S x ↦ T x`. -/
noncomputable def rangeIsometryOfInnerEq (S : M →ₗ[𝕜] E) (T : M →ₗ[𝕜] F)
    (h : ∀ x y, ⟪S x, S y⟫_𝕜 = ⟪T x, T y⟫_𝕜) : range S ≃ₗᵢ[𝕜] range T :=
  let e : range S ≃ₗ[𝕜] range T := S.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_eq_of_inner_eq S T h)).trans T.quotKerEquivRange)
  have he (x : M) (hx : S x ∈ range S := mem_range_self S x) :
      (e ⟨S x, hx⟩ : F) = T x := by
    simp [e]
  LinearEquiv.isometryOfInner (𝕜 := 𝕜) e (fun (x y : range S) => by
    rcases x with ⟨x, hx⟩
    rcases hx with ⟨x, rfl⟩
    rcases y with ⟨y, hy⟩
    rcases hy with ⟨y, rfl⟩
    simp only [Submodule.coe_inner]
    rw [he x, he y]
    exact (h x y).symm)

/-- The range isometry induced by equal pullback inner products sends `S x` to `T x`. -/
@[simp] theorem rangeIsometryOfInnerEq_apply (S : M →ₗ[𝕜] E) (T : M →ₗ[𝕜] F)
    (h : ∀ x y, ⟪S x, S y⟫_𝕜 = ⟪T x, T y⟫_𝕜) (x : M)
    (hx : S x ∈ range S := mem_range_self S x) :
    rangeIsometryOfInnerEq S T h ⟨S x, hx⟩ = ⟨T x, mem_range_self T x⟩ := by
  apply Subtype.ext
  simp [rangeIsometryOfInnerEq]

end LinearMap
