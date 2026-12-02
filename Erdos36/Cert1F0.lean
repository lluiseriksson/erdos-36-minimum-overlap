import Erdos36.Cert1Data

namespace Erdos36

def cert1F0a_nodes : List Int := [
    -512, -498, -493, -489, -482, -470, -456, -444, -435, -428, -423, -418, -413, -406, -398, -389,
    -380, -371, -363, -357, -352, -347, -342, -337, -331, -325, -318, -310
  ]
def cert1F0a_tags : List Nat := [
    1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1F0a_ok :
    checkSegF cert1 (-512) (-310) cert1F0a_nodes cert1F0a_tags (33306797702) = true := by decide

def cert1F0b_nodes : List Int := [
    -310, -302, -294, -286, -279, -272, -266, -261, -256, -251, -246, -241, -236, -231, -226, -220,
    -214, -208, -202, -197, -192, -187, -182, -177, -172, -167, -162, -156
  ]
def cert1F0b_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1F0b_ok :
    checkSegF cert1 (-310) (-156) cert1F0b_nodes cert1F0b_tags (11058711755) = true := by decide

def cert1F0c_nodes : List Int := [
    -156, -150, -144, -137, -130, -123, -116, -110, -104, -98, -92, -87, -82, -77, -72, -67,
    -62, -57, -52, -47, -42, -37, -32, -27, -22, -17, -12, -7
  ]
def cert1F0c_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1F0c_ok :
    checkSegF cert1 (-156) (-7) cert1F0c_nodes cert1F0c_tags (11195757610) = true := by decide

end Erdos36
