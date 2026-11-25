# Stream `dropprune` — energy and known-test prunes of Section 10

Prefix `DropPrune`. All modules live in `lean/Erdos513/DropPrune*.lean`,
namespace `Erdos513.DropPrune`. Paper: tex 570-575.

Status legend: PLANNED (statement fixed, not yet compiled), BUILT (exit=0 on
the VM), STABLE (BUILT and frozen; will not be edited again).

## Setting used by every statement

    variable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f)
      (hd : K.gap 0=K.gap 1) (hE : K.gap 2<K.gap 1)
      (hcap : K.Capped (85459/50000))
    open SurrogateDModels DropParameters   -- height, ceiling, Model, model, a, b, t, xi, point

## Planned deliverable statements (written before proving; see below for status)

    -- quadratic weight of the model norm (0, 1/5, 1/4)
    def eta : Model → ℚ | .order2 => 0 | .orders3to5 => 1/5 | .order6up => 1/4

    def knownN (X Y : ℝ) : ℝ := 2+X^2+Y^2
    def knownM (X Y : ℝ) : ℝ := (2+X)^2+Y^2
    def knownV (X c : ℝ) : ℝ := 2*(1+2*X^2+2*X*c)
    def knownBound (η X Y c : ℝ) : ℝ :=
      Real.sqrt (knownN X Y)-
        knownV X c/(2*Real.sqrt (knownN X Y)*(Real.sqrt (knownM X Y)+Real.sqrt (knownN X Y))^2)-
        η*(2+X^2)*Y^2/(knownM X Y*Real.sqrt (knownM X Y))

    -- 1. energy
    theorem energy : (a K)^(2*height (model K))+(b K)^(2*ceiling (model K))≤(85459/50000)^2-2

    -- 2. known test
    theorem known_test {X Y : ℝ} (hX0 : 0≤X) (hX : X≤(a K)^height (model K))
        (hY0 : 0≤Y) (hY : Y≤(b K)^ceiling (model K)) :
        knownN X Y≤(85459/50000)*knownBound (eta (model K)) X Y (Real.cos (Real.pi*t K))

    -- 3. rational box tests (kernel-checkable) and soundness
    def InBox (lo hi : Fin 3 → ℚ) (p : Fin 3 → ℝ) : Prop := ∀ i, (lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)
    def energyPrune (m : Model) (lo hi : Fin 3 → ℚ) : Bool
    def knownPrune (m : Model) (lo hi : Fin 3 → ℚ) : Bool
    theorem energyPrune_sound (lo hi : Fin 3 → ℚ) (h : energyPrune (model K) lo hi=true) :
        ¬InBox lo hi (point K)
    theorem knownPrune_sound (lo hi : Fin 3 → ℚ) (h : knownPrune (model K) lo hi=true) :
        ¬InBox lo hi (point K)

`lo`/`hi` are the lower/upper corners `![a_lo,b_lo,t_lo]`, `![a_hi,b_hi,t_hi]`.

## Files and status

(updated below as modules are built)
