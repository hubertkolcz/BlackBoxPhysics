-- Module STEMProofs.DDTResearch.GlobalPolicyPart00, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalPolicyData
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace DDT.GlobalPolicyNumeric
theorem chunk_certificate_0 : chunkOK 0 = true := by decide +kernel
theorem chunk_certificate_1 : chunkOK 1 = true := by decide +kernel
theorem chunk_certificate_2 : chunkOK 2 = true := by decide +kernel
theorem chunk_certificate_3 : chunkOK 3 = true := by decide +kernel
theorem chunk_certificate_4 : chunkOK 4 = true := by decide +kernel
theorem chunk_certificate_5 : chunkOK 5 = true := by decide +kernel
theorem chunk_certificate_6 : chunkOK 6 = true := by decide +kernel
theorem chunk_certificate_7 : chunkOK 7 = true := by decide +kernel
#print axioms chunk_certificate_7
end DDT.GlobalPolicyNumeric
