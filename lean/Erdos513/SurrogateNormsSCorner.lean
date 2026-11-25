import Erdos513.SurrogateNormsSCornerCore
import Erdos513.SurrogateNormsSCornerUpper
import Erdos513.SurrogateNormsSCornerRoots00
import Erdos513.SurrogateNormsSCornerRoots01
import Erdos513.SurrogateNormsSCornerRoots02
import Erdos513.SurrogateNormsSCornerRoots03
import Erdos513.SurrogateNormsSCornerRoots04
import Erdos513.SurrogateNormsSCornerRoots05
import Erdos513.SurrogateNormsSCornerRoots06
import Erdos513.SurrogateNormsSCornerRoots07
import Erdos513.SurrogateNormsSCornerRoots08
import Erdos513.SurrogateNormsSCornerRoots09
import Erdos513.SurrogateNormsSCornerRoots10
import Erdos513.SurrogateNormsSCornerRoots11
import Erdos513.SurrogateNormsSCornerRoots12
import Erdos513.SurrogateNormsSCornerRoots13
import Erdos513.SurrogateNormsSCornerRoots14
import Erdos513.SurrogateNormsSCornerRoots15
import Erdos513.SurrogateNormsSCornerSamples000
import Erdos513.SurrogateNormsSCornerSamples001
import Erdos513.SurrogateNormsSCornerSamples002
import Erdos513.SurrogateNormsSCornerSamples003
import Erdos513.SurrogateNormsSCornerSamples004
import Erdos513.SurrogateNormsSCornerSamples005
import Erdos513.SurrogateNormsSCornerSamples006
import Erdos513.SurrogateNormsSCornerSamples007
import Erdos513.SurrogateNormsSCornerSamples008
import Erdos513.SurrogateNormsSCornerSamples009
import Erdos513.SurrogateNormsSCornerSamples010
import Erdos513.SurrogateNormsSCornerSamples011
import Erdos513.SurrogateNormsSCornerSamples012
import Erdos513.SurrogateNormsSCornerSamples013
import Erdos513.SurrogateNormsSCornerSamples014
import Erdos513.SurrogateNormsSCornerSamples015
import Erdos513.SurrogateNormsSCornerSamples100
import Erdos513.SurrogateNormsSCornerSamples101
import Erdos513.SurrogateNormsSCornerSamples102
import Erdos513.SurrogateNormsSCornerSamples103
import Erdos513.SurrogateNormsSCornerSamples104
import Erdos513.SurrogateNormsSCornerSamples105
import Erdos513.SurrogateNormsSCornerSamples106
import Erdos513.SurrogateNormsSCornerSamples107
import Erdos513.SurrogateNormsSCornerSamples108
import Erdos513.SurrogateNormsSCornerSamples109
import Erdos513.SurrogateNormsSCornerSamples110
import Erdos513.SurrogateNormsSCornerSamples111
import Erdos513.SurrogateNormsSCornerSamples112
import Erdos513.SurrogateNormsSCornerSamples113
import Erdos513.SurrogateNormsSCornerSamples114
import Erdos513.SurrogateNormsSCornerSamples115
import Erdos513.SurrogateNormsSCornerSamples200
import Erdos513.SurrogateNormsSCornerSamples201
import Erdos513.SurrogateNormsSCornerSamples202
import Erdos513.SurrogateNormsSCornerSamples203
import Erdos513.SurrogateNormsSCornerSamples204
import Erdos513.SurrogateNormsSCornerSamples205
import Erdos513.SurrogateNormsSCornerSamples206
import Erdos513.SurrogateNormsSCornerSamples207
import Erdos513.SurrogateNormsSCornerSamples208
import Erdos513.SurrogateNormsSCornerSamples209
import Erdos513.SurrogateNormsSCornerSamples210
import Erdos513.SurrogateNormsSCornerSamples211
import Erdos513.SurrogateNormsSCornerSamples212
import Erdos513.SurrogateNormsSCornerSamples213
import Erdos513.SurrogateNormsSCornerSamples214
import Erdos513.SurrogateNormsSCornerSamples215
namespace Erdos513.SurrogateSCorner
open SurrogateSamples SurrogateNorms SurrogateCoefficientMean SurrogateParameter
open scoped BigOperators
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem block_cover (P : ZMod 256 → Prop)
    (h : ∀ b t : Fin 16, P ((16*b.val+t.val:ℕ):ZMod 256)) (j : ZMod 256) : P j := by
  have hj : j.val<256 := ZMod.val_lt j
  let b : Fin 16 := ⟨j.val/16,by omega⟩
  let t : Fin 16 := ⟨j.val%16,by omega⟩
  have he : ((16*b.val+t.val:ℕ):ZMod 256)=j := by
    have hn : 16*b.val+t.val=j.val := by dsimp [b,t]; omega
    rw [hn]
    exact ZMod.natCast_zmod_val j
  exact he ▸ h b t

theorem roots_checked : ∀ k : ZMod 256, gridRoot 30 48 k=roots k := by
  apply block_cover
  intro b t
  fin_cases b
  · exact roots_checked_00 t
  · exact roots_checked_01 t
  · exact roots_checked_02 t
  · exact roots_checked_03 t
  · exact roots_checked_04 t
  · exact roots_checked_05 t
  · exact roots_checked_06 t
  · exact roots_checked_07 t
  · exact roots_checked_08 t
  · exact roots_checked_09 t
  · exact roots_checked_10 t
  · exact roots_checked_11 t
  · exact roots_checked_12 t
  · exact roots_checked_13 t
  · exact roots_checked_14 t
  · exact roots_checked_15 t
theorem errors_checked : ∀ k : ZMod 256, gridRootError 30 48 k ≤ rootError := by
  apply block_cover
  intro b t
  fin_cases b
  · exact errors_checked_00 t
  · exact errors_checked_01 t
  · exact errors_checked_02 t
  · exact errors_checked_03 t
  · exact errors_checked_04 t
  · exact errors_checked_05 t
  · exact errors_checked_06 t
  · exact errors_checked_07 t
  · exact errors_checked_08 t
  · exact errors_checked_09 t
  · exact errors_checked_10 t
  · exact errors_checked_11 t
  · exact errors_checked_12 t
  · exact errors_checked_13 t
  · exact errors_checked_14 t
  · exact errors_checked_15 t
theorem samples_equal : ∀ k : Fin 3, ∀ j : ZMod 256,
    sampleFromRoots (c k) roots j=samplePoints k j := by
  intro k
  apply block_cover
  intro b t
  fin_cases k <;> fin_cases b
  · exact samples_equal_000 t
  · exact samples_equal_001 t
  · exact samples_equal_002 t
  · exact samples_equal_003 t
  · exact samples_equal_004 t
  · exact samples_equal_005 t
  · exact samples_equal_006 t
  · exact samples_equal_007 t
  · exact samples_equal_008 t
  · exact samples_equal_009 t
  · exact samples_equal_010 t
  · exact samples_equal_011 t
  · exact samples_equal_012 t
  · exact samples_equal_013 t
  · exact samples_equal_014 t
  · exact samples_equal_015 t
  · exact samples_equal_100 t
  · exact samples_equal_101 t
  · exact samples_equal_102 t
  · exact samples_equal_103 t
  · exact samples_equal_104 t
  · exact samples_equal_105 t
  · exact samples_equal_106 t
  · exact samples_equal_107 t
  · exact samples_equal_108 t
  · exact samples_equal_109 t
  · exact samples_equal_110 t
  · exact samples_equal_111 t
  · exact samples_equal_112 t
  · exact samples_equal_113 t
  · exact samples_equal_114 t
  · exact samples_equal_115 t
  · exact samples_equal_200 t
  · exact samples_equal_201 t
  · exact samples_equal_202 t
  · exact samples_equal_203 t
  · exact samples_equal_204 t
  · exact samples_equal_205 t
  · exact samples_equal_206 t
  · exact samples_equal_207 t
  · exact samples_equal_208 t
  · exact samples_equal_209 t
  · exact samples_equal_210 t
  · exact samples_equal_211 t
  · exact samples_equal_212 t
  · exact samples_equal_213 t
  · exact samples_equal_214 t
  · exact samples_equal_215 t
theorem samples_checked : ∀ k : Fin 3, ∀ j : ZMod 256,
    graphCheck kernelQ (21/125) (samplePoints k j)
      (witnesses k j).1 (witnesses k j).2.1 (witnesses k j).2.2=true := by
  intro k
  apply block_cover
  intro b t
  fin_cases k <;> fin_cases b
  · exact samples_checked_000 t
  · exact samples_checked_001 t
  · exact samples_checked_002 t
  · exact samples_checked_003 t
  · exact samples_checked_004 t
  · exact samples_checked_005 t
  · exact samples_checked_006 t
  · exact samples_checked_007 t
  · exact samples_checked_008 t
  · exact samples_checked_009 t
  · exact samples_checked_010 t
  · exact samples_checked_011 t
  · exact samples_checked_012 t
  · exact samples_checked_013 t
  · exact samples_checked_014 t
  · exact samples_checked_015 t
  · exact samples_checked_100 t
  · exact samples_checked_101 t
  · exact samples_checked_102 t
  · exact samples_checked_103 t
  · exact samples_checked_104 t
  · exact samples_checked_105 t
  · exact samples_checked_106 t
  · exact samples_checked_107 t
  · exact samples_checked_108 t
  · exact samples_checked_109 t
  · exact samples_checked_110 t
  · exact samples_checked_111 t
  · exact samples_checked_112 t
  · exact samples_checked_113 t
  · exact samples_checked_114 t
  · exact samples_checked_115 t
  · exact samples_checked_200 t
  · exact samples_checked_201 t
  · exact samples_checked_202 t
  · exact samples_checked_203 t
  · exact samples_checked_204 t
  · exact samples_checked_205 t
  · exact samples_checked_206 t
  · exact samples_checked_207 t
  · exact samples_checked_208 t
  · exact samples_checked_209 t
  · exact samples_checked_210 t
  · exact samples_checked_211 t
  · exact samples_checked_212 t
  · exact samples_checked_213 t
  · exact samples_checked_214 t
  · exact samples_checked_215 t
theorem rational_margin_checked : (1/20:ℚ) < numerator-(171/100:ℚ)*∑ k, upper k := by
  have hu : upper=upperLiteral := by
    funext k
    fin_cases k
    · exact upper_checked_0
    · exact upper_checked_1
    · exact upper_checked_2
  rw [hu]
  exact literal_margin_checked

noncomputable def sampleNorm : MagnitudeNorm (Fin 3) :=
  graphMagnitudeNorm admissible_completeKernel (by norm_num : (0:ℝ) ≤ 21/125)
    (by norm_num : (21/125:ℝ) ≤ 1/4)

theorem mean_bound (k : Fin 3) : value sampleNorm (coefficientVector (c k)) ≤ (upper k:ℝ) := by
  apply rational_mean_bound_from_roots sampleNorm (c k) 30 48 (by decide +kernel) phase_checked
    roots (fun _ => rootError) (fun j => (witnesses k j).2.2) (shifts k) (momentRoots k)
    roots_checked errors_checked
  · intro j
    rw [samples_equal k j]
    have h := graphCheck_sound kernelQ (21/125) (samplePoints k j)
      (witnesses k j).1 (witnesses k j).2.1 (witnesses k j).2.2 (samples_checked k j)
    have hk : (fun i j : Fin 3 => (kernelQ i j:ℝ))=completeKernel := by
      funext i j
      by_cases hij : i=j <;> simp [kernelQ,completeKernel,hij]
    rw [hk] at h
    change complexSurrogate completeKernel (21/125) (fun i => pointValue (samplePoints k j i)) ≤ _
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  · exact (moments_checked k).1
  · exact (moments_checked k).2

/-- Strict directed lower bound for this actual circle-integral margin.
This is a single corner certificate, not yet a positive box certificate. -/
theorem actual_margin_pos :
    (1/20:ℝ)<coefficientMargin sampleNorm (171/100) (numerator:ℝ)
      (fun k => coefficientVector (c k)) := by
  have h := directed_margin_lower sampleNorm (fun k => coefficientVector (c k))
    (C:=171/100) (N:=(numerator:ℝ)) (lower:=(numerator:ℝ)) (by norm_num) le_rfl
    (fun k => (upper k:ℝ)) mean_bound
  have hn : (1/20:ℝ)<(numerator:ℝ)-(171/100:ℝ)*∑ k, (upper k:ℝ) := by
    have hn := (Rat.cast_lt (K:=ℝ)).mpr rational_margin_checked
    norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_mul,Rat.cast_sum] at hn
    exact hn
  exact hn.trans_le h

end Erdos513.SurrogateSCorner
