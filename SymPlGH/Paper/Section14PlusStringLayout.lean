module

public import SymPlGH.Paper.Section14PlusStringFold
public import SymPlGH.Paper.Section14PlusFoldLayout

/-!
# The sets of the classes reached by the strings in the layout of the list of the fold (proof of Lemma 14.36)

In the layout of the list of the fold over the discs (`PlusFoldLayout`) the second part starts at `clsBase`, the
set of the key at position `i` is at `clsIdx = clsBase + i`, and the first part holds, at `labIdx r x i v`, the set of
the tuples of `Inv` at which the map of the label key at position `i` takes the value `v`. When the keys of the second
part are the keys of the members of `clsDefs` in their order (`hkeys`: node by node, every node after its arms), the
set of a key is the set of the classes reached from a reached summand (`hset`), the name `ν_Y` of the letter of a leaf
`Y` is the value of the label key at position `posName Y`, and the code of the bijection `b_c` of the slot `c` of `Y`
with child `ch` is the value of the label key at `posB Y c ch` (`hnu`, `hbv`), the members of `clsDefs` at `clsBase`
denote the relations of the layout (`clsDefs_denotesAt_layout`, the field `denCls`) and are preserved where the sets
of the classes reached are (`clsDefs_closed_layout`, the field `closedCls`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation

attribute [local instance] Classical.propDecidable

variable {D : RibbonDiagram} {d r : ℕ} {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
  {G Off : Type} [Group G] [Fintype G] [MulAction G (Fin r)] [Fintype Off] [Nonempty Off]
  {Context : Type} (Ly : PlusFoldLayout Context) {arity : Context → ℕ}

/-- The index of the set `{ν_Y = v}` in the first part, at `{a • ν_Y = x}`: the value `a⁻¹ • x`. -/
def layoutNameIdx (x : Context) (posName : ℕ → ℕ) (Y : ℕ) (a : G) (v : Fin r) : ℕ :=
  Ly.labIdx r x (posName Y) (a⁻¹ • v).val

/-- The index of the set `{b_c = a}` of the slot `c` of `Y` with child `ch` in the first part. -/
def layoutBIdx (x : Context) (codeG : G → Fin r) (posB : ℕ → ℕ → ℕ → ℕ) (Y c ch : ℕ) (a : G) : ℕ :=
  Ly.labIdx r x (posB Y c ch) (codeG a).val

theorem labIdx_lt_clsBase (x : Context) {i v : ℕ} (hi : i < (Ly.labKeys x).length) (hv : v < r) :
    Ly.labIdx r x i v < Ly.clsBase r x := by
  simp only [PlusFoldLayout.labIdx, PlusFoldLayout.clsBase, Nat.mul_zero, Nat.zero_add]
  have : i * r + v < (Ly.labKeys x).length * r := by
    calc i * r + v < i * r + r := by omega
      _ = (i + 1) * r := by ring
      _ ≤ (Ly.labKeys x).length * r := Nat.mul_le_mul_right _ hi
  omega

variable {Ly}

/-- **The relation of the layout at the member of a node and a key** is the set of the classes reached from a
reached summand, when the keys of the second part are those of `clsDefs` in their order. -/
theorem layoutRel_clsKeyIdx (x : Context) {dom : (xx : Context) → (Fin (arity xx) → Fin d) → Prop}
    {labMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r}
    {clsSet : (xx : Context) → Ly.ClsKey → (Fin (arity xx) → Fin d) → Prop}
    {discSet : (xx : Context) → Ly.DiscKey → (Fin (arity xx) → Fin d) → Prop}
    {dirMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r}
    {F : StringReach D (Fin (arity x) → Fin d) Ω K G (Fin r) Off} {N : ℕ}
    (kc : Ly.ClsKey → ℕ × ClsKey F)
    (hkeys : (Ly.clsKeys x).map kc = List.ofFn fun i : Fin (N * clsKeyCount F) =>
      (i.val / clsKeyCount F,
        (clsKeyEquiv F).symm ⟨i.val % clsKeyCount F, Nat.mod_lt _ (clsKeyCount_pos F)⟩))
    (hset : ∀ k z, clsSet x k z ↔ F.station (kc k).2.2.1 (kc k).2.2.2.1 ∧
      F.stringSet (dom x) (kc k).1 (kc k).2.1 (kc k).2.2.1
        (kc k).2.2.2.1 (kc k).2.2.2.2 z) :
    ∀ Y < N, ∀ κ : ClsKey F, ∀ z,
      Ly.layoutRel r dom labMap clsSet discSet dirMap x (clsKeyIdx F (Ly.clsBase r x) Y κ) z ↔
        F.station κ.2.1 κ.2.2.1 ∧ F.stringSet (dom x) Y κ.1 κ.2.1
          κ.2.2.1 κ.2.2.2 z := by
  intro Y hY κ z
  set M' := clsKeyCount F
  have hM : 0 < M' := clsKeyCount_pos F
  set i := Y * M' + (clsKeyEquiv F κ).val with hi
  have hlt : i < N * M' := by
    have h1 := (clsKeyEquiv F κ).isLt
    have : (Y + 1) * M' ≤ N * M' := Nat.mul_le_mul_right _ hY
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hlen : (Ly.clsKeys x).length = N * M' := by
    rw [← List.length_map kc, hkeys, List.length_ofFn]
  have hik : i < (Ly.clsKeys x).length := hlen ▸ hlt
  have hkey : kc (Ly.clsKeys x)[i] = (Y, κ) := by
    have e1 : kc (Ly.clsKeys x)[i] = ((Ly.clsKeys x).map kc)[i]'(by simpa using hik) :=
      (List.getElem_map kc).symm
    rw [e1, List.getElem_of_eq hkeys, List.getElem_ofFn]
    have hdiv : i / M' = Y := by
      rw [hi, Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (clsKeyEquiv F κ).isLt, Nat.zero_add]
    have hmod : i % M' = (clsKeyEquiv F κ).val := by
      rw [hi, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (clsKeyEquiv F κ).isLt]
    simp only [Prod.mk.injEq]
    refine ⟨hdiv, ?_⟩
    rw [Equiv.symm_apply_eq]
    exact Fin.ext hmod
  have hidx : clsKeyIdx F (Ly.clsBase r x) Y κ = Ly.clsIdx r x i := by
    unfold clsKeyIdx PlusFoldLayout.clsIdx
    rfl
  rw [hidx, Ly.layoutRel_cls r x hik, hset, hkey]


/-- **The members of the sets of the classes reached are preserved in the layout** (the field `closedCls`) where the
sets of the classes reached from the reached summands are. -/
theorem clsDefs_closed_layout (x : Context) {op : Fin d → Fin d → Fin d → Fin d}
    {dom : (xx : Context) → (Fin (arity xx) → Fin d) → Prop}
    {labMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r}
    {clsSet : (xx : Context) → Ly.ClsKey → (Fin (arity xx) → Fin d) → Prop}
    {discSet : (xx : Context) → Ly.DiscKey → (Fin (arity xx) → Fin d) → Prop}
    {dirMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r}
    {F : StringReach D (Fin (arity x) → Fin d) Ω K G (Fin r) Off} {N : ℕ}
    (kc : Ly.ClsKey → ℕ × ClsKey F)
    (hkeys : (Ly.clsKeys x).map kc = List.ofFn fun i : Fin (N * clsKeyCount F) =>
      (i.val / clsKeyCount F,
        (clsKeyEquiv F).symm ⟨i.val % clsKeyCount F, Nat.mod_lt _ (clsKeyCount_pos F)⟩))
    (hset : ∀ k z, clsSet x k z ↔ F.station (kc k).2.2.1 (kc k).2.2.2.1 ∧
      F.stringSet (dom x) (kc k).1 (kc k).2.1 (kc k).2.2.1
        (kc k).2.2.2.1 (kc k).2.2.2.2 z)
    (nameIdx : ℕ → G → Fin r → ℕ) (bIdx : ℕ → ℕ → ℕ → G → ℕ)
    (hpres : ∀ Y < N, ∀ (a : G) (ς : Off) (ω : Ω), F.station ς ω → ∀ H : K,
      PreservesRelation op (F.stringSet (dom x) Y a ς ω H)) :
    ∀ i (h : i < (clsDefs (r := r) F nameIdx bIdx (Ly.clsBase r x) N).length),
      PreservesRelation op (Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.clsBase r x + i)) :=
  clsDefs_closed (layoutRel_clsKeyIdx x kc hkeys hset) hpres

/-- **The members of the sets of the classes reached denote the relations of the layout at the second part** (the
field `denCls`), when the keys of the second part are those of `clsDefs` in their order, the set of every key is the
set of the classes reached from a reached summand, and the names of the leaves and the codes of the bijections of the
slots are the maps of the first part at the label keys `posName Y`, `posB Y c ch`. -/
theorem clsDefs_denotesAt_layout (x : Context) (hr : 0 < r) {dom : (xx : Context) → (Fin (arity xx) → Fin d) → Prop}
    {labMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r}
    {clsSet : (xx : Context) → Ly.ClsKey → (Fin (arity xx) → Fin d) → Prop}
    {discSet : (xx : Context) → Ly.DiscKey → (Fin (arity xx) → Fin d) → Prop}
    {dirMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r} {lab : ℕ → (Fin (arity x) → Fin d) → Fin r}
    {F : StringReach D (Fin (arity x) → Fin d) Ω K G (Fin r) Off} (M : F.StringMatch) {N : ℕ}
    (kc : Ly.ClsKey → ℕ × ClsKey F)
    (hkeys : (Ly.clsKeys x).map kc = List.ofFn fun i : Fin (N * clsKeyCount F) =>
      (i.val / clsKeyCount F,
        (clsKeyEquiv F).symm ⟨i.val % clsKeyCount F, Nat.mod_lt _ (clsKeyCount_pos F)⟩))
    (hset : ∀ k z, clsSet x k z ↔ F.station (kc k).2.2.1 (kc k).2.2.2.1 ∧
      F.stringSet (dom x) (kc k).1 (kc k).2.1 (kc k).2.2.1
        (kc k).2.2.2.1 (kc k).2.2.2.2 z)
    (posName : ℕ → ℕ) (hposName : ∀ Y, posName Y < (Ly.labKeys x).length)
    (hnu : ∀ Y z, dom x z → ∀ h : posName Y < (Ly.labKeys x).length,
      labMap x (Ly.labCode (Ly.labKeys x)[posName Y]) z = F.nu Y z)
    (codeG : G → Fin r) (hcode : Function.Injective codeG) (posB : ℕ → ℕ → ℕ → ℕ)
    (hposB : ∀ Y c ch, posB Y c ch < (Ly.labKeys x).length)
    (hbv : ∀ Y c ch z, dom x z →
      ∀ h : posB Y c ch < (Ly.labKeys x).length,
      labMap x (Ly.labCode (Ly.labKeys x)[posB Y c ch]) z = codeG (D.bSlot (F.lv z) Y c ch)) :
    DenotesAt (dom x) lab (Ly.clsBase r x)
      (clsDefs (r := r) F (layoutNameIdx Ly x posName) (layoutBIdx Ly x codeG posB)
        (Ly.clsBase r x) N)
      (Ly.layoutRel r dom labMap clsSet discSet dirMap x) := by
  refine clsDefs_denotesAt M (fun Y a v => labIdx_lt_clsBase Ly x (hposName Y) (a⁻¹ • v).isLt)
    (fun Y c ch a => labIdx_lt_clsBase Ly x (hposB Y c ch) (codeG a).isLt) (fun Y a v z => ?_)
    (fun Y c ch a z => ?_) (fun Y hY κ z => ?_)
  · unfold layoutNameIdx
    rw [Ly.layoutRel_lab r hr x (hposName Y) (a⁻¹ • v).isLt]
    refine and_congr_right fun hd => ?_
    rw [hnu Y z hd (hposName Y), Fin.val_inj]
    exact ⟨fun h => by rw [h, smul_inv_smul], fun h => by rw [← h, inv_smul_smul]⟩
  · unfold layoutBIdx
    rw [Ly.layoutRel_lab r hr x (hposB Y c ch) (codeG a).isLt]
    refine and_congr_right fun hd => ?_
    rw [hbv Y c ch z hd (hposB Y c ch), Fin.val_inj]
    exact hcode.eq_iff
  · exact layoutRel_clsKeyIdx x kc hkeys hset Y hY κ z

end SymPlGH.Paper.Section14Record
