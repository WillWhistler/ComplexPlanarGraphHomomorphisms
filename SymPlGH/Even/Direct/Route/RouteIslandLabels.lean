module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreProbe
public import SymPlGH.Even.Direct.Route.RouteIslandCore

/-!
# The label classes, the local and leaf entries and the port bound of the island cores of the route

Lemma 14.37.

The labels of the island core coupons of the table with the island cores fall into four classes by their kinds: the
closures (`coreCloseL`), the unit and the split of the enlarged COPY (`coreLocalL`), the strips (`coreStripL`) and the
leaves (`coreLeafL`), apart from each other. The closure, unit and split entries are finitely many: those listed by the
keys of the route data and the two words of the unit and the split on each side (`coreLocals`, `mem_coreLocals`). A
leaf entry is determined by its output word, so on finitely many output words `Zs` the leaf entries are finitely many
(`coreLeafEntries`, `mem_coreLeafEntries`). The outputs of the closure, unit and split entries and the leaves on `Zs`
with their two rails are bounded by `coreK` (`coreK_out`, `coreK_leaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The label classes -/

section Classes

variable (coreOf : ℕ → Option CoreKind)

/-- **The closure labels**: the labels of kind `cl`. -/
def coreCloseL (l : ℕ) : Bool :=
  match coreOf l with
  | some (.cl _ _) => true
  | _ => false

/-- **The local labels**: the unit and the split of the enlarged COPY. -/
def coreLocalL (l : ℕ) : Bool :=
  match coreOf l with
  | some (.cu _) => true
  | some (.dp _) => true
  | _ => false

/-- **The leaf labels**: the labels of kind `dl`. -/
def coreLeafL (l : ℕ) : Bool :=
  match coreOf l with
  | some (.dl _) => true
  | _ => false

/-- **A strip label is neither a closure nor a local label.** -/
theorem coreStrip_disj (l : ℕ) (h : coreStripL coreOf l = true) :
    coreCloseL coreOf l = false ∧ coreLocalL coreOf l = false := by
  unfold coreStripL at h
  unfold coreCloseL coreLocalL
  split at h <;> simp_all

/-- **A leaf label is neither a closure, a local nor a strip label.** -/
theorem coreLeaf_disj (l : ℕ) (h : coreLeafL coreOf l = true) :
    (coreCloseL coreOf l || coreLocalL coreOf l) = false ∧ coreStripL coreOf l = false := by
  unfold coreLeafL at h
  unfold coreCloseL coreLocalL coreStripL
  split at h <;> simp_all

/-- A closing core label comes from a closing chart. -/
theorem exists_cl_of_coreCloseL {l : ℕ} (h : coreCloseL coreOf l = true) : ∃ s ch, coreOf l = some (.cl s ch) := by
  unfold coreCloseL at h
  split at h
  · rename_i s ch hk
    exact ⟨s, ch, hk⟩
  · exact absurd h (by simp)

/-- A local core label comes from a cup or a duplication. -/
theorem exists_local_of_coreLocalL {l : ℕ} (h : coreLocalL coreOf l = true) :
    ∃ s, coreOf l = some (.cu s) ∨ coreOf l = some (.dp s) := by
  unfold coreLocalL at h
  split at h
  · rename_i s hk
    exact ⟨s, Or.inl hk⟩
  · rename_i s hk
    exact ⟨s, Or.inr hk⟩
  · exact absurd h (by simp)

/-- A leaf core label comes from a decoder leaf. -/
theorem exists_dl_of_coreLeafL {l : ℕ} (h : coreLeafL coreOf l = true) : ∃ s, coreOf l = some (.dl s) := by
  unfold coreLeafL at h
  split at h
  · rename_i s hk
    exact ⟨s, hk⟩
  · exact absurd h (by simp)

end Classes

/-! ## The local and leaf entries and the bound of the ports -/

section Entries

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup)
  (slAt : ∀ (s : Bool) (Y : Word), Option (OExpr (C.datum f conj).signature ((enlargedLegWord (T.L.strand s)).map C.lo)
    ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo)))
  (dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
    (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo)))
  (lab : IslandShape → ℕ)

variable (T κ) in
/-- **The closure, unit and split entries of the island cores**: the closure keys of the route data, and on each side
the unit on the two rails into the enlarged leg and the split of the enlarged leg into two. -/
def coreLocals : List (ℕ × Word × Word) :=
  (κ.keys (T := T)).filterMap (fun key => match key with
    | .occ l u v => if coreCloseL (routeCoreOf T lab) l then some (l, u, v) else none
    | _ => none) ++
  [false, true].flatMap fun s =>
    [(coreLabel T lab (.cu s), [(T.L.strand s, true), (T.L.strand s, false)], enlargedLegWord (T.L.strand s)),
      (coreLabel T lab (.dp s), enlargedLegWord (T.L.strand s),
        enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s))]

/-- The cup and duplication labels of a side are core local entries. -/
theorem mem_coreLocals_side (s : Bool) :
    (coreLabel T lab (.cu s), [(T.L.strand s, true), (T.L.strand s, false)], enlargedLegWord (T.L.strand s)) ∈
        coreLocals T κ lab ∧
      (coreLabel T lab (.dp s), enlargedLegWord (T.L.strand s),
        enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s)) ∈ coreLocals T κ lab := by
  constructor <;> exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, by cases s <;> simp, by simp⟩)

/-- **Every closure, unit and split entry of the island cores is listed** (Lemma 14.37). -/
theorem mem_coreLocals (l : ℕ) (us vs : Word) (e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
    (hl : (coreCloseL (routeCoreOf T lab) l || coreLocalL (routeCoreOf T lab) l) = true)
    (he : ∀ k, routeCoreOf T lab l = some k → H.coreAt f conj nodup slAt dlAt (H.clAtOf f conj lab) k us vs = some e) :
    (l, us, vs) ∈ coreLocals T κ lab := by
  rcases Bool.or_eq_true_iff.mp hl with hc | hc
  · obtain ⟨s, ch, hk⟩ := exists_cl_of_coreCloseL _ hc
    have he' := he _ hk
    simp only [RouteCoupons.coreAt] at he'
    unfold RouteCoupons.clAtOf at he'
    split_ifs at he' with h
    refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨.occ l us vs, ?_, ?_⟩)
    · rw [routeCoreOf_label hk]
      exact h.1
    · simp [hc]
  · obtain ⟨s, hk | hk⟩ := exists_local_of_coreLocalL _ hc
    · have he' := he _ hk
      simp only [RouteCoupons.coreAt] at he'
      split_ifs at he' with h
      rw [routeCoreOf_label hk, h.1, h.2]
      exact (mem_coreLocals_side lab s).1
    · have he' := he _ hk
      simp only [RouteCoupons.coreAt] at he'
      split_ifs at he' with h
      rw [routeCoreOf_label hk, h.1, h.2]
      exact (mem_coreLocals_side lab s).2

variable (T) in
/-- **The leaf entries of the island cores on given output words**: on each side the enlarged leaf into every word of
`Zs`. -/
def coreLeafEntries (Zs : List Word) : List (ℕ × Word × Word) :=
  Zs.flatMap fun Z => [false, true].map fun s =>
    (coreLabel T lab (.dl s), [(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)]), Z)

/-- **Every leaf entry of the island cores on the words `Zs` is listed** (Lemma 14.37). -/
theorem mem_coreLeafEntries (Zs : List Word) (l : ℕ) (us vs : Word)
    (e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)) (hl : coreLeafL (routeCoreOf T lab) l = true)
    (he : ∀ k, routeCoreOf T lab l = some k → H.coreAt f conj nodup slAt dlAt (H.clAtOf f conj lab) k us vs = some e)
    (hZ : vs ∈ Zs) : (l, us, vs) ∈ coreLeafEntries T lab Zs := by
  obtain ⟨s, hk⟩ := exists_dl_of_coreLeafL _ hl
  have he' := he _ hk
  simp only [RouteCoupons.coreAt] at he'
  split_ifs at he' with h
  refine List.mem_flatMap.mpr ⟨vs, hZ, List.mem_map.mpr ⟨s, by cases s <;> simp, ?_⟩⟩
  rw [routeCoreOf_label hk, h]

/-- **The bound of the ports of the island cores**: the enlarged legs and the doubled enlarged legs, and the words of
`Zs` with their two rails. -/
def coreK (Zs : List Word) : ℕ := 6 + (Zs.map List.length).sum + 2

/-- The core bound is positive. -/
theorem one_le_coreK (Zs : List Word) : 1 ≤ coreK Zs := by
  unfold coreK
  omega

/-- The core bound is at least the length of every leaf word plus two. -/
theorem coreK_leaf (Zs : List Word) : ∀ Z ∈ Zs, Z.length + 2 ≤ coreK Zs := by
  intro Z hZ
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hZ)
  unfold coreK
  omega

/-- **The outputs of the closure, unit and split entries are within the bound** (Lemma 14.37). -/
theorem coreK_out (Zs : List Word) (l : ℕ) (us vs : Word)
    (e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
    (hl : (coreCloseL (routeCoreOf T lab) l || coreLocalL (routeCoreOf T lab) l) = true)
    (he : ∀ k, routeCoreOf T lab l = some k → H.coreAt f conj nodup slAt dlAt (H.clAtOf f conj lab) k us vs = some e) :
    vs.length ≤ coreK Zs := by
  have h6 : vs.length ≤ 6 := by
    rcases Bool.or_eq_true_iff.mp hl with hc | hc
    · obtain ⟨s, ch, hk⟩ := exists_cl_of_coreCloseL _ hc
      have he' := he _ hk
      simp only [RouteCoupons.coreAt] at he'
      rw [RouteCoupons.clAtOf_target H he']
      simp
    · obtain ⟨s, hk | hk⟩ := exists_local_of_coreLocalL _ hc
      · have he' := he _ hk
        simp only [RouteCoupons.coreAt] at he'
        split_ifs at he' with h
        rw [h.2]
        simp [enlargedLegWord]
      · have he' := he _ hk
        simp only [RouteCoupons.coreAt] at he'
        split_ifs at he' with h
        rw [h.2]
        simp [enlargedLegWord]
  unfold coreK
  omega

end Entries

end SymPlGH.Record.Direct
