# Conditional inputs of the native relative filled comparison

There are no added hypotheses, proof stand-ins, or unproved existence assertions
in the completed C3 construction. The following are the two explicit conditional
input records already fixed by N48 of the frozen ledger
`77ad0c25c1d4eea009b9d57007c4388a19c48bb26fea43b2fefc59013f71ffaa`.
This register documents their ownership; it introduces no new assumption.

| Frozen input statement | Consumption | Size estimate for an inhabitant | Expected mathematical object |
|---|---|---|---|
| `C5CorrectedFilling c hc` | The `filling` field of `C5RelativeFilledComparison c hc P`; its topology, punctured identification and height occur in that record and its punctured map. | Several thousand Lean lines, owned by C5; not measured in this seat. | The free proper quotient of the unit-corrected toric tube for the specified native fan, with its holomorphic height, charts and marked punctured quotient. |
| `C5RelativeFilledComparison c hc P` | The explicit argument `S` of `relativeFilledComparison_zero_framing`; its restriction identifies the filled comparison with the prescribed annular map. | Hundreds to thousands of Lean lines, owned by C5; not measured in this seat. | A homeomorphism of the recorded native filled neighborhood onto the recorded corrected filling that restricts to `nativeAnnularComparison P hc`. |

The complete statements, including every field, are in
`Center/Native/Complex/RelativeAttachment.lean` and were compared textually
with the frozen record. C3 proves the conditional zero-framing consequence.
It neither constructs nor asserts existence of either input record.
`constructedPeriodInput`, `nativeMarkedCuspReceipt_exists`, and all N46
boundary conclusions use neither antecedent.
