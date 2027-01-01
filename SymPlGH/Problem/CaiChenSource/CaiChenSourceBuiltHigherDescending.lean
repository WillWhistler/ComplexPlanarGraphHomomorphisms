module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltHigherPacketsSemantic
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassStatesRayTableSource
public import SymPlGH.Problem.CaiChen.CaiChenDescendingMarginalSemanticBridge

/-!
# Descending from source-built higher packets

The current ray table and class packets are printed by costed
programs. The next marginal support frame is obtained by the
survivor, union, and projection programs. The lower-support
preservation condition remains a separate hypothesis.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- At a valid two-coordinate high split, the original-marginal row
prefix has the expected arity. -/
theorem originalMarginalPrefixArity_eq_highSplit
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount) :
    originalMarginalPrefixArity P L (input, suffix) =
      rowArity + 1 := by
  simp only [originalMarginalPrefixArity]
  omega

/-- The packet marginal at the printed high split is the original
weighted CSP marginal used by the descending semantic bridge. -/
theorem originalSplitMarginal_eq_highSplit
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount)
    (hcount :
      (originalMarginalPrefixArity P L
          (input, suffix) + 1) + suffix =
        input.val.variableCount) :
    HEq (originalSplitMarginal P L (input, suffix) hcount)
      (input.val.nonplanarMarginal L input.property
        ((rowArity + 1) + 1) suffix hhigh) := by
  have hprefix := originalMarginalPrefixArity_eq_highSplit
    P L input rowArity suffix hhigh
  simp only [originalSplitMarginal]
  generalize hfront : originalMarginalPrefixArity
    P L (input, suffix) = front at hprefix hcount ⊢
  cases hprefix
  rfl

/-- The split marginal agrees with the original at the base. -/
theorem originalSplitMarginal_heq_of_base
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (source : OriginalRaySource P L)
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hbase : source.val.1 = (input, suffix))
    (hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount)
    (hcount :
      (originalMarginalPrefixArity P L source.val.1 + 1) +
        source.val.1.2 =
          source.val.1.1.val.variableCount) :
    HEq (originalSplitMarginal P L source.val.1 hcount)
      (input.val.nonplanarMarginal L input.property
        ((rowArity + 1) + 1) suffix hhigh) := by
  generalize hvariable : source.val.1 = base at hbase hcount ⊢
  cases hbase
  exact originalSplitMarginal_eq_highSplit
    P L input rowArity suffix hhigh hcount

/-- Transport a higher-row packet across equality of its row arity
and heterogeneous equality of the underlying marginal functions. -/
noncomputable def LocalHigherRowPacket.ofHEq
    {d n m : ℕ} (P : Presentation d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    {g : (Fin (m + 1) → Fin d) → P.K}
    (hn : n = m) (hfg : HEq f g)
    (packet : LocalHigherRowPacket P f) :
    LocalHigherRowPacket P g := by
  cases hn
  have heq : f = g := eq_of_heq hfg
  cases heq
  exact packet

/-- Transporting a packet keeps its vectors. -/
@[simp] theorem LocalHigherRowPacket.ofHEq_vector
    {d n m : ℕ} (P : Presentation d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    {g : (Fin (m + 1) → Fin d) → P.K}
    (hn : n = m) (hfg : HEq f g)
    (packet : LocalHigherRowPacket P f)
    (classId colour : Fin d) :
    (packet.ofHEq P hn hfg).vector classId colour =
      packet.vector classId colour := by
  cases hn
  have heq : f = g := eq_of_heq hfg
  cases heq
  rfl

/-- Transporting a packet keeps its labels. -/
@[simp] theorem LocalHigherRowPacket.ofHEq_label
    {d n m : ℕ} (P : Presentation d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    {g : (Fin (m + 1) → Fin d) → P.K}
    (hn : n = m) (hfg : HEq f g)
    (packet : LocalHigherRowPacket P f)
    (pre : Fin m → Fin d) :
    (packet.ofHEq P hn hfg).label pre =
      packet.label
        (fun index => pre (Fin.cast hn index)) := by
  cases hn
  have heq : f = g := eq_of_heq hfg
  cases heq
  rfl

/-- Class-frame facts travel with a packet when the high marginal
is written using an equal coordinate count. -/
theorem higherPacketFacts_ofHEq
    {d n m : ℕ} (P : Presentation d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    {g : (Fin (m + 1) → Fin d) → P.K}
    (hn : n = m) (hfg : HEq f g)
    (packet : LocalHigherRowPacket P f)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (classOf : (List Unit × List (List (Fin d))) → Fin d)
    (packets : List
      (List P.K × (List Unit × List (List (Fin d)))))
    (hpackets : ∀ entry ∈ packets,
      entry.1 = List.ofFn (packet.vector
        (classOf entry.2)) ∧
      entry.2.1.length = n ∧
      (∀ row ∈ entry.2.2, row.length = n) ∧
      PreservesRelation operation
        (fun pre => packet.label pre =
          some (classOf entry.2)) ∧
      MalTsevFrame
        (fun pre => packet.label pre =
          some (classOf entry.2))
        (fun pre => List.ofFn pre ∈ entry.2.2))
    (hcover : ∀ (pre : Fin n → Fin d)
        (classId : Fin d),
      packet.label pre = some classId →
        ∃ entry ∈ packets,
          classOf entry.2 = classId) :
    let transported := packet.ofHEq P hn hfg
    (∀ entry ∈ packets,
      entry.1 = List.ofFn (transported.vector
        (classOf entry.2)) ∧
      entry.2.1.length = m ∧
      (∀ row ∈ entry.2.2, row.length = m) ∧
      PreservesRelation operation
        (fun pre => transported.label pre =
          some (classOf entry.2)) ∧
      MalTsevFrame
        (fun pre => transported.label pre =
          some (classOf entry.2))
        (fun pre => List.ofFn pre ∈ entry.2.2)) ∧
    (∀ (pre : Fin m → Fin d)
        (classId : Fin d),
      transported.label pre = some classId →
        ∃ entry ∈ packets,
          classOf entry.2 = classId) := by
  cases hn
  have heq : f = g := eq_of_heq hfg
  cases heq
  simpa only [LocalHigherRowPacket.ofHEq] using
    And.intro hpackets hcover

end SymPlGH.Problem.CaiChen
