-- Module STEMProofs.DDTResearch.GlobalPolicyChecks, part of the Lean proof described in README.md.
-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.
import STEMProofs.DDTResearch.GlobalPolicyPart00
import STEMProofs.DDTResearch.GlobalPolicyPart01
import STEMProofs.DDTResearch.GlobalPolicyPart02
import STEMProofs.DDTResearch.GlobalPolicyPart03
import STEMProofs.DDTResearch.GlobalPolicyPart04
import STEMProofs.DDTResearch.GlobalPolicyPart05
import STEMProofs.DDTResearch.GlobalPolicyPart06
import STEMProofs.DDTResearch.GlobalPolicyPart07
import STEMProofs.DDTResearch.GlobalPolicyPart08
import STEMProofs.DDTResearch.GlobalPolicyPart09
import STEMProofs.DDTResearch.GlobalPolicyPart10
import STEMProofs.DDTResearch.GlobalPolicyPart11
import STEMProofs.DDTResearch.GlobalPolicyPart12
import STEMProofs.DDTResearch.GlobalPolicyPart13
import STEMProofs.DDTResearch.GlobalPolicyPart14
import STEMProofs.DDTResearch.GlobalPolicyPart15
import Mathlib.Tactic.IntervalCases
namespace DDT.GlobalPolicyNumeric
theorem chunk_certificate (chunk : Nat) (hc : chunk < 128) : chunkOK chunk = true := by
  interval_cases chunk
  · exact chunk_certificate_0
  · exact chunk_certificate_1
  · exact chunk_certificate_2
  · exact chunk_certificate_3
  · exact chunk_certificate_4
  · exact chunk_certificate_5
  · exact chunk_certificate_6
  · exact chunk_certificate_7
  · exact chunk_certificate_8
  · exact chunk_certificate_9
  · exact chunk_certificate_10
  · exact chunk_certificate_11
  · exact chunk_certificate_12
  · exact chunk_certificate_13
  · exact chunk_certificate_14
  · exact chunk_certificate_15
  · exact chunk_certificate_16
  · exact chunk_certificate_17
  · exact chunk_certificate_18
  · exact chunk_certificate_19
  · exact chunk_certificate_20
  · exact chunk_certificate_21
  · exact chunk_certificate_22
  · exact chunk_certificate_23
  · exact chunk_certificate_24
  · exact chunk_certificate_25
  · exact chunk_certificate_26
  · exact chunk_certificate_27
  · exact chunk_certificate_28
  · exact chunk_certificate_29
  · exact chunk_certificate_30
  · exact chunk_certificate_31
  · exact chunk_certificate_32
  · exact chunk_certificate_33
  · exact chunk_certificate_34
  · exact chunk_certificate_35
  · exact chunk_certificate_36
  · exact chunk_certificate_37
  · exact chunk_certificate_38
  · exact chunk_certificate_39
  · exact chunk_certificate_40
  · exact chunk_certificate_41
  · exact chunk_certificate_42
  · exact chunk_certificate_43
  · exact chunk_certificate_44
  · exact chunk_certificate_45
  · exact chunk_certificate_46
  · exact chunk_certificate_47
  · exact chunk_certificate_48
  · exact chunk_certificate_49
  · exact chunk_certificate_50
  · exact chunk_certificate_51
  · exact chunk_certificate_52
  · exact chunk_certificate_53
  · exact chunk_certificate_54
  · exact chunk_certificate_55
  · exact chunk_certificate_56
  · exact chunk_certificate_57
  · exact chunk_certificate_58
  · exact chunk_certificate_59
  · exact chunk_certificate_60
  · exact chunk_certificate_61
  · exact chunk_certificate_62
  · exact chunk_certificate_63
  · exact chunk_certificate_64
  · exact chunk_certificate_65
  · exact chunk_certificate_66
  · exact chunk_certificate_67
  · exact chunk_certificate_68
  · exact chunk_certificate_69
  · exact chunk_certificate_70
  · exact chunk_certificate_71
  · exact chunk_certificate_72
  · exact chunk_certificate_73
  · exact chunk_certificate_74
  · exact chunk_certificate_75
  · exact chunk_certificate_76
  · exact chunk_certificate_77
  · exact chunk_certificate_78
  · exact chunk_certificate_79
  · exact chunk_certificate_80
  · exact chunk_certificate_81
  · exact chunk_certificate_82
  · exact chunk_certificate_83
  · exact chunk_certificate_84
  · exact chunk_certificate_85
  · exact chunk_certificate_86
  · exact chunk_certificate_87
  · exact chunk_certificate_88
  · exact chunk_certificate_89
  · exact chunk_certificate_90
  · exact chunk_certificate_91
  · exact chunk_certificate_92
  · exact chunk_certificate_93
  · exact chunk_certificate_94
  · exact chunk_certificate_95
  · exact chunk_certificate_96
  · exact chunk_certificate_97
  · exact chunk_certificate_98
  · exact chunk_certificate_99
  · exact chunk_certificate_100
  · exact chunk_certificate_101
  · exact chunk_certificate_102
  · exact chunk_certificate_103
  · exact chunk_certificate_104
  · exact chunk_certificate_105
  · exact chunk_certificate_106
  · exact chunk_certificate_107
  · exact chunk_certificate_108
  · exact chunk_certificate_109
  · exact chunk_certificate_110
  · exact chunk_certificate_111
  · exact chunk_certificate_112
  · exact chunk_certificate_113
  · exact chunk_certificate_114
  · exact chunk_certificate_115
  · exact chunk_certificate_116
  · exact chunk_certificate_117
  · exact chunk_certificate_118
  · exact chunk_certificate_119
  · exact chunk_certificate_120
  · exact chunk_certificate_121
  · exact chunk_certificate_122
  · exact chunk_certificate_123
  · exact chunk_certificate_124
  · exact chunk_certificate_125
  · exact chunk_certificate_126
  · exact chunk_certificate_127
theorem row_certificate (node : Nat) (hn : node < 4096) : rowOK node = true := by
  have hc := chunk_certificate (node / 32) (by omega)
  have hj := (List.all_eq_true.mp hc) (node % 32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 32*(node / 32)+node%32 = node := by omega
  simpa only [he] using hj
theorem cycle_rate_sum : rateInteger 585 0 + rateInteger 1170 0 + rateInteger 2340 1 = 4*denominator := by
  decide +kernel
#print axioms row_certificate
#print axioms cycle_rate_sum
end DDT.GlobalPolicyNumeric
