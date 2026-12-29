-- Module STEMProofs.DDTResearch.GlobalPolicyPart01, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalPolicyData
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace DDT.GlobalPolicyNumeric
theorem chunk_certificate_8 : chunkOK 8 = true := by decide +kernel
theorem chunk_certificate_9 : chunkOK 9 = true := by decide +kernel
theorem chunk_certificate_10 : chunkOK 10 = true := by decide +kernel
theorem chunk_certificate_11 : chunkOK 11 = true := by decide +kernel
theorem chunk_certificate_12 : chunkOK 12 = true := by decide +kernel
theorem chunk_certificate_13 : chunkOK 13 = true := by decide +kernel
theorem chunk_certificate_14 : chunkOK 14 = true := by decide +kernel
theorem chunk_certificate_15 : chunkOK 15 = true := by decide +kernel
#print axioms chunk_certificate_15
end DDT.GlobalPolicyNumeric
