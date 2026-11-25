/- The three-pivot transport formula at actual consecutive knots.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, equation (transport).
Prepared with AI assistance. -/
import Erdos513.ThreeKnotProfiles

namespace Erdos513.ThreeKnotTransport
open Complex MixedTransport ThreeKnotProfiles
noncomputable section

def pivot (E : ℕ) (j : ℤ) : Fin 3 := if j≤0 then 0 else if j≤E then 1 else 2
def factors (a b : ℝ) (E : ℕ) (j : ℤ) : Fin 3 → ℝ :=
  if j≤0 then ![1,a^(-j),a^(-j)*b^((E:ℤ)-j)]
  else if j≤E then ![a^j,1,b^((E:ℤ)-j)]
  else ![a^j*b^(j-(E:ℤ)),b^(j-(E:ℤ)),1]

theorem factor_pivot (a b : ℝ) (E : ℕ) (j : ℤ) : factors a b E j (pivot E j)=1 := by
  by_cases h0 : j≤0
  · simp [factors,pivot,h0]
  · by_cases h1 : j≤E <;> simp [factors,pivot,h0,h1]

theorem factors_transport (a b : ℝ) (E : ℕ) (j : ℤ) (ha : a≠0) (hb : b≠0)
    (u : Fin 3 → ℂ) (h01 : u 1=((a^(-j):ℝ):ℂ)*u 0)
    (h12 : u 2=((b^((E:ℤ)-j):ℝ):ℂ)*u 1) (k : Fin 3) :
    u k=u (pivot E j)*(factors a b E j k:ℂ) := by
  have hA : (a:ℂ)≠0 := by exact_mod_cast ha
  have hB : (b:ℂ)≠0 := by exact_mod_cast hb
  have h01' : u 0=((a^j:ℝ):ℂ)*u 1 := by
    rw [h01]
    simp only [zpow_neg,Complex.ofReal_inv]
    field_simp
  have h12' : u 1=((b^(j-(E:ℤ)):ℝ):ℂ)*u 2 := by
    rw [h12,show j-(E:ℤ)=-((E:ℤ)-j) by omega]
    simp only [zpow_neg,Complex.ofReal_inv]
    field_simp
  simp only [zpow_neg,Complex.ofReal_inv,Complex.ofReal_zpow] at h01 h12 h01' h12'
  by_cases h0 : j≤0
  · fin_cases k <;> norm_num [factors,pivot,h0]
    · simpa only [mul_comm] using h01
    · rw [h12,h01]; ring
  · by_cases h1 : j≤E
    · fin_cases k <;> norm_num [factors,pivot,h0,h1]
      · simpa only [mul_comm] using h01'
      · simpa only [mul_comm] using h12
    · fin_cases k <;> norm_num [factors,pivot,h0,h1]
      · rw [h01',h12']; ring
      · simpa only [mul_comm] using h12'

def knotCoefficients {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (j : ℤ) (l : Fin 3) : ℂ :=
  ThreeKnotProfiles.coefficient f (a.radius (k+l.val)) (a.index (k+1)) j

theorem actual_transport {f : ℂ → ℂ} (a : Knots f) (k : ℕ) (j : ℤ) (l : Fin 3) :
    knotCoefficients a k j l=knotCoefficients a k j (pivot (a.gap (k+1)) j)*
      (factors (a.radius k/a.radius (k+1)) (a.radius (k+1)/a.radius (k+2)) (a.gap (k+1)) j l:ℂ) := by
  apply factors_transport
  · exact div_ne_zero (a.radius_pos k).ne' (a.radius_pos (k+1)).ne'
  · exact div_ne_zero (a.radius_pos (k+1)).ne' (a.radius_pos (k+2)).ne'
  · have h := ThreeKnotProfiles.same_anchor_transport (a.radius_pos k) (a.radius_pos (k+1))
      (a.upper_active k) (a.lower_active (k+1)) j
    simpa [knotCoefficients] using h
  · have h := shared_anchor_transport (a.radius_pos (k+1)) (a.radius_pos (k+2))
      (a.upper_active (k+1)) (a.lower_active (k+2)) (a.index (k+1)) j
    rw [←a.gap_cast (k+1)] at h
    simpa [knotCoefficients,Nat.add_assoc] using h

end
end Erdos513.ThreeKnotTransport
