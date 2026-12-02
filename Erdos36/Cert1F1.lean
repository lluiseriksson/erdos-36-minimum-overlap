import Erdos36.Cert1Data

namespace Erdos36

def cert1F1a_nodes : List Int := [
    -7, -2, 3, 9, 15, 21, 27, 34, 41, 48, 55, 62, 68, 74, 80, 86,
    91, 96, 101, 106, 111, 116, 121, 126, 131, 136, 141, 146
  ]
def cert1F1a_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1F1a_ok :
    checkSegF cert1 (-7) (146) cert1F1a_nodes cert1F1a_tags (11037200775) = true := by decide

def cert1F1b_nodes : List Int := [
    146, 151, 156, 161, 166, 171, 177, 183, 189, 196, 203, 210, 218, 225, 232, 239,
    245, 251, 256, 261, 266, 271, 276, 281, 286, 292, 298, 305
  ]
def cert1F1b_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1F1b_ok :
    checkSegF cert1 (146) (305) cert1F1b_nodes cert1F1b_tags (10553940150) = true := by decide

def cert1F1c_nodes : List Int := [
    305, 311, 317, 322, 327, 332, 337, 342, 348, 355, 363, 372, 382, 392, 402, 411,
    418, 423, 427, 432, 439, 449, 462, 476, 485, 489, 493, 501, 512
  ]
def cert1F1c_tags : List Nat := [
    1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2,
    2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1F1c_ok :
    checkSegF cert1 (305) (512) cert1F1c_nodes cert1F1c_tags (29233496263) = true := by decide

end Erdos36
