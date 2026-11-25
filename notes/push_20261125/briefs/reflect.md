# Stream `reflect` — finite Taylor reversal for local knots
Prefix: `LocalKnotsReversal`. Notes: `notes/push_20261125/reflect.md`. Budget: ~1.5 h.

Deliver `lean/Erdos513/LocalKnotsReversal.lean` with

    theorem LocalKnots.exists_reversed {f : ℂ → ℂ} (hf : Differentiable ℂ f)
        (K : LocalKnots f) {C D : ℝ} (hCD : C<D) (hK : K.Capped C) :
        ∃ (g : ℂ → ℂ) (_ : Differentiable ℂ g) (K' : LocalKnots g), K'.Capped D ∧
          (∀ l : Fin 3, K'.gap l=K.gap l.rev) ∧
          (∀ l : Fin 3, K'.radius l=(K.radius l.rev)⁻¹)

    theorem riseFlat_of_drop (h : DropExclusion) : RiseFlatExclusion

Pattern to copy: `MixedPlateauLength.reversed_plateau_bound`. Tools:
`MixedTaylorTruncation` (`taylor`, `isMax_taylor`, `eventually_strict_cap`),
`MixedPolynomialReflection` (`reflected_isMax`, `reflected_cap`,
`differentiable_eval`). `g` is the reflected Taylor polynomial of large degree.
Paper: tex lines 213-216. If a stronger statement is cheap, also record how the
normalized coefficients of `g` at the reversed knots relate to those of `f`
(the peak stream may want it), but the two theorems above are the deliverable.
