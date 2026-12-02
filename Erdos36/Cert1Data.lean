import Erdos36.CertCore

namespace Erdos36

def cert1 : CertData where
  h1Num := 2
  h2Num := 6
  hDen  := 100
  cosTerms := [
    ⟨380, 399280, -59840, -23899⟩,
    ⟨541, 189333, 102440, 7340⟩,
    ⟨794, 15452, -13475, -13187⟩,
    ⟨995, 18664, 10817, 3807⟩
  ]
  sinTerms := [
    ⟨96, -51451⟩,
    ⟨160, -92983⟩,
    ⟨256, -86518⟩,
    ⟨352, -41164⟩,
    ⟨448, -4846⟩
  ]
  alpha := 350824
  glo   := 50097
  ghi   := 0
  beta  := 60085
  c0    := 0
  d0    := -635152
  dM     := 512
  nodesM := []
  tagsM  := []
  dF     := 512
  nodesF := []
  tagsF  := []

end Erdos36
