/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.SeedQ4N11K2Packed
namespace CertBounds.Witnesses.Q4N11K2
open AdditiveWitness Seed_Q4_N11_K2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Independent coordinate certificate for the supplied systematic binary stabilizer basis. -/
def witness : Data 11 18 26 where
  stab i := wordOfString 11 (stab.getD i.val "")
  norm i := wordOfString 11 (norm.getD i.val "")
  stabRank := rankOfLists 11 18 (by decide) (List.range 18)
    ((List.range 18).map fun i => String.ofList ((List.range 18).map fun j => if i=j then '1' else '0'))
    ((List.range 18).map fun i => 2^i)
  normRank := rankOfLists 11 26 (by decide) coordBasis coordBasisInv ((List.range 26).map fun i => 2^i)
  stabInNorm i := bitsOfString 26 (stabInNorm.getD i.val "")
  infoSets := (infoSets.zip packedInfoRows).map (infoOfLists 11 26 (by decide))


end CertBounds.Witnesses.Q4N11K2
