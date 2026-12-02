import Erdos36.Cert1Data

namespace Erdos36

def cert1M1a_nodes : List Int := [
    -478, -466, -442, -394, -292, -128, -56, -29, -20, -17, -16, -15, -13, -12, -10, -4,
    14, 65, 205, 374, 455, 504, 538, 563, 580, 590, 596
  ]
def cert1M1a_tags : List Nat := [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1M1a_ok :
    checkSegM cert1 (-478) (596) cert1M1a_nodes cert1M1a_tags (1125048276037909) = true := by decide

def cert1M1b_nodes : List Int := [
    596, 599, 600, 602, 607, 615, 626, 639, 650, 658, 664, 668, 670, 671, 672, 674,
    678, 684, 692, 702, 712, 721, 728, 732, 734, 735, 736
  ]
def cert1M1b_tags : List Nat := [
    1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1M1b_ok :
    checkSegM cert1 (596) (736) cert1M1b_nodes cert1M1b_tags (217328550328) = true := by decide

def cert1M1c_nodes : List Int := [
    736, 738, 741, 746, 754, 765, 778, 791, 801, 808, 813, 816, 817, 818, 820, 824,
    830, 836, 839, 840, 841, 843, 848, 859, 881, 927, 1024
  ]
def cert1M1c_tags : List Nat := [
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 1,
    1, 1, 1, 2, 2, 0, 2, 0, 0, 0
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1M1c_ok :
    checkSegM cert1 (736) (1024) cert1M1c_nodes cert1M1c_tags (33964597648) = true := by decide

end Erdos36
