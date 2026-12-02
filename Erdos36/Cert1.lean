import Erdos36.CertChecker
import Erdos36.Cert1Data
import Erdos36.Cert1M0
import Erdos36.Cert1M1
import Erdos36.Cert1F0
import Erdos36.Cert1F1

namespace Erdos36

theorem cert1_summary_ok : checkCertSummary cert1 (1125906123271393) (106385904255) 761 2000 = true := by decide

theorem cert1_sound {f : ℝ → ℝ} {Ω : ℝ} (hf : ValidProfile f)
    (hΩ : ∀ x ∈ Set.Icc (-2 : ℝ) 2, overlap f x ≤ Ω)
    (hEM_lo : cert1.h1 ≤ (∫ x in (-2 : ℝ)..2, x * overlap f x))
    (hEM_hi : (∫ x in (-2 : ℝ)..2, x * overlap f x) ≤ cert1.h2) :
    (761 : ℝ) / 2000 ≤ Ω := by
  have hM0 := (checkSegM_sound cert1 (-1024) (-703) cert1M0a_nodes cert1M0a_tags (151149008925) cert1M0a_ok)
  have hM1 := seg_combine_M hM0 (checkSegM_sound cert1 (-703) (-612) cert1M0b_nodes cert1M0b_tags (54482039648) cert1M0b_ok)
  have hM2 := seg_combine_M hM1 (checkSegM_sound cert1 (-612) (-478) cert1M0c_nodes cert1M0c_tags (400923036935) cert1M0c_ok)
  have hM3 := seg_combine_M hM2 (checkSegM_sound cert1 (-478) (596) cert1M1a_nodes cert1M1a_tags (1125048276037909) cert1M1a_ok)
  have hM4 := seg_combine_M hM3 (checkSegM_sound cert1 (596) (736) cert1M1b_nodes cert1M1b_tags (217328550328) cert1M1b_ok)
  have hM5 := seg_combine_M hM4 (checkSegM_sound cert1 (736) (1024) cert1M1c_nodes cert1M1c_tags (33964597648) cert1M1c_ok)
  have hF0 := (checkSegF_sound cert1 (-512) (-310) cert1F0a_nodes cert1F0a_tags (33306797702) cert1F0a_ok)
  have hF1 := seg_combine_F hF0 (checkSegF_sound cert1 (-310) (-156) cert1F0b_nodes cert1F0b_tags (11058711755) cert1F0b_ok)
  have hF2 := seg_combine_F hF1 (checkSegF_sound cert1 (-156) (-7) cert1F0c_nodes cert1F0c_tags (11195757610) cert1F0c_ok)
  have hF3 := seg_combine_F hF2 (checkSegF_sound cert1 (-7) (146) cert1F1a_nodes cert1F1a_tags (11037200775) cert1F1a_ok)
  have hF4 := seg_combine_F hF3 (checkSegF_sound cert1 (146) (305) cert1F1b_nodes cert1F1b_tags (10553940150) cert1F1b_ok)
  have hF5 := seg_combine_F hF4 (checkSegF_sound cert1 (305) (512) cert1F1c_nodes cert1F1c_tags (29233496263) cert1F1c_ok)
  have hM_full : ∫ x in (-2 : ℝ)..2, max 0 (PsiM cert1 x) ≤ ((1125906123271393 : Int) : ℝ) / Sr := by
    have hM := hM5
    have hlo : ((-1024 : Int) : ℝ) / (cert1.dM : ℝ) = -2 := by unfold cert1; norm_num
    have hhi : ((1024 : Int) : ℝ) / (cert1.dM : ℝ) = 2 := by unfold cert1; norm_num
    rw [hlo, hhi] at hM
    exact le_trans hM (le_of_eq (by push_cast; ring))
  have hF_full : ∫ t in (-1 : ℝ)..1, max 0 (PsiF cert1 t) ≤ ((106385904255 : Int) : ℝ) / Sr := by
    have hF := hF5
    have hlo : ((-512 : Int) : ℝ) / (cert1.dF : ℝ) = -1 := by unfold cert1; norm_num
    have hhi : ((512 : Int) : ℝ) / (cert1.dF : ℝ) = 1 := by unfold cert1; norm_num
    rw [hlo, hhi] at hF
    exact le_trans hF (le_of_eq (by push_cast; ring))
  exact verifyCertSummary_sound cert1 (1125906123271393) (106385904255) 761 2000 (by decide)
    cert1_summary_ok hM_full hF_full hf hΩ hEM_lo hEM_hi

end Erdos36
