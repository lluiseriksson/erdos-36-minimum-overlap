import Erdos36.CertChecker
import Erdos36.Cert0Data
import Erdos36.Cert0M0
import Erdos36.Cert0M1
import Erdos36.Cert0M2
import Erdos36.Cert0M3
import Erdos36.Cert0M4
import Erdos36.Cert0M5
import Erdos36.Cert0M6
import Erdos36.Cert0M7
import Erdos36.Cert0F0
import Erdos36.Cert0F1
import Erdos36.Cert0F2
import Erdos36.Cert0F3
import Erdos36.Cert0F4
import Erdos36.Cert0F5

namespace Erdos36

theorem cert0_summary_ok : checkCertSummary cert0 (1125903321347156) (3943299287) 761 2000 = true := by decide

theorem cert0_sound {f : ℝ → ℝ} {Ω : ℝ} (hf : ValidProfile f)
    (hΩ : ∀ x ∈ Set.Icc (-2 : ℝ) 2, overlap f x ≤ Ω)
    (hEM_lo : cert0.h1 ≤ (∫ x in (-2 : ℝ)..2, x * overlap f x))
    (hEM_hi : (∫ x in (-2 : ℝ)..2, x * overlap f x) ≤ cert0.h2) :
    (761 : ℝ) / 2000 ≤ Ω := by
  have hM0 := (checkSegM_sound cert0 (-8192) (-6424) cert0M0a_nodes cert0M0a_tags (8940842994) cert0M0a_ok)
  have hM1 := seg_combine_M hM0 (checkSegM_sound cert0 (-6424) (-5892) cert0M0b_nodes cert0M0b_tags (1878425976) cert0M0b_ok)
  have hM2 := seg_combine_M hM1 (checkSegM_sound cert0 (-5892) (-5621) cert0M1a_nodes cert0M1a_tags (234479708) cert0M1a_ok)
  have hM3 := seg_combine_M hM2 (checkSegM_sound cert0 (-5621) (-5418) cert0M1b_nodes cert0M1b_tags (408069957) cert0M1b_ok)
  have hM4 := seg_combine_M hM3 (checkSegM_sound cert0 (-5418) (-5054) cert0M2a_nodes cert0M2a_tags (6557582152) cert0M2a_ok)
  have hM5 := seg_combine_M hM4 (checkSegM_sound cert0 (-5054) (-4884) cert0M2b_nodes cert0M2b_tags (374064057) cert0M2b_ok)
  have hM6 := seg_combine_M hM5 (checkSegM_sound cert0 (-4884) (-4642) cert0M3a_nodes cert0M3a_tags (1808976025) cert0M3a_ok)
  have hM7 := seg_combine_M hM6 (checkSegM_sound cert0 (-4642) (-4427) cert0M3b_nodes cert0M3b_tags (1988551551) cert0M3b_ok)
  have hM8 := seg_combine_M hM7 (checkSegM_sound cert0 (-4427) (-2743) cert0M4a_nodes cert0M4a_tags (73579298621823) cert0M4a_ok)
  have hM9 := seg_combine_M hM8 (checkSegM_sound cert0 (-2743) (4569) cert0M4b_nodes cert0M4b_tags (1052277230316097) cert0M4b_ok)
  have hM10 := seg_combine_M hM9 (checkSegM_sound cert0 (4569) (4998) cert0M5a_nodes cert0M5a_tags (7878578926) cert0M5a_ok)
  have hM11 := seg_combine_M hM10 (checkSegM_sound cert0 (4998) (5346) cert0M5b_nodes cert0M5b_tags (181486152) cert0M5b_ok)
  have hM12 := seg_combine_M hM11 (checkSegM_sound cert0 (5346) (5498) cert0M6a_nodes cert0M6a_tags (407764745) cert0M6a_ok)
  have hM13 := seg_combine_M hM12 (checkSegM_sound cert0 (5498) (5894) cert0M6b_nodes cert0M6b_tags (8847553964) cert0M6b_ok)
  have hM14 := seg_combine_M hM13 (checkSegM_sound cert0 (5894) (6427) cert0M7a_nodes cert0M7a_tags (7132877161) cert0M7a_ok)
  have hM15 := seg_combine_M hM14 (checkSegM_sound cert0 (6427) (8192) cert0M7b_nodes cert0M7b_tags (153155868) cert0M7b_ok)
  have hF0 := (checkSegF_sound cert0 (-4096) (-2670) cert0F0_nodes cert0F0_tags (1022304122) cert0F0_ok)
  have hF1 := seg_combine_F hF0 (checkSegF_sound cert0 (-2670) (-1479) cert0F1_nodes cert0F1_tags (572328181) cert0F1_ok)
  have hF2 := seg_combine_F hF1 (checkSegF_sound cert0 (-1479) (-130) cert0F2_nodes cert0F2_tags (481779541) cert0F2_ok)
  have hF3 := seg_combine_F hF2 (checkSegF_sound cert0 (-130) (1272) cert0F3_nodes cert0F3_tags (651805482) cert0F3_ok)
  have hF4 := seg_combine_F hF3 (checkSegF_sound cert0 (1272) (2525) cert0F4_nodes cert0F4_tags (457877296) cert0F4_ok)
  have hF5 := seg_combine_F hF4 (checkSegF_sound cert0 (2525) (4096) cert0F5_nodes cert0F5_tags (757204665) cert0F5_ok)
  have hM_full : ∫ x in (-2 : ℝ)..2, max 0 (PsiM cert0 x) ≤ ((1125903321347156 : Int) : ℝ) / Sr := by
    have hM := hM15
    have hlo : ((-8192 : Int) : ℝ) / (cert0.dM : ℝ) = -2 := by unfold cert0; norm_num
    have hhi : ((8192 : Int) : ℝ) / (cert0.dM : ℝ) = 2 := by unfold cert0; norm_num
    rw [hlo, hhi] at hM
    exact le_trans hM (le_of_eq (by push_cast; ring))
  have hF_full : ∫ t in (-1 : ℝ)..1, max 0 (PsiF cert0 t) ≤ ((3943299287 : Int) : ℝ) / Sr := by
    have hF := hF5
    have hlo : ((-4096 : Int) : ℝ) / (cert0.dF : ℝ) = -1 := by unfold cert0; norm_num
    have hhi : ((4096 : Int) : ℝ) / (cert0.dF : ℝ) = 1 := by unfold cert0; norm_num
    rw [hlo, hhi] at hF
    exact le_trans hF (le_of_eq (by push_cast; ring))
  exact verifyCertSummary_sound cert0 (1125903321347156) (3943299287) 761 2000 (by decide)
    cert0_summary_ok hM_full hF_full hf hΩ hEM_lo hEM_hi

end Erdos36
