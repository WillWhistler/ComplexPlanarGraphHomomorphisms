module

public import SymPlGH.Paper.Section14PlusKeyRotPerm
public import SymPlGH.Paper.Section14PlusKeyRotCtx
public import SymPlGH.Paper.Section14PlusDiscRotTransReaders
public import SymPlGH.Paper.Section14PlusDetachedReaderPos

/-!
# The right contexts of the transport readers of a rotation

The left reader has only its own target current on the right of its
transport suffix. The right reader has also the left target, if present.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws0 : WordProgram) (X : CompressedExpansion P.R.signature)
  {H : Type} [Group H] (σ : Fin P.R.letters → H)
  (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐘" ps:arg => (Cat.pws ws0 ps).map X.letterOf
local notation "𝐘𝐝" ps:arg => (WordNode.dualWord (Cat.pws ws0 ps)).map X.letterOf
local notation "𝐂" => CExpr.cctx X (Cat.plusProgram ws0)
local notation "𝐐" c:arg => rotPorts Cat ws0 c
local notation "𝐏" c:arg => Cat.ports ws0 c
local notation "𝐀" so:arg => 𝐘 (tgtPortsO Cat ws0 so)

private theorem cctx_side_key (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (so : Option (ℕ × ℕ)) (m : ℕ)
    (key : PlusVarKey) (hk : (sideKeysO i s D so)[m]? = some key) :
    ∃ t < D.length, key = .trans i s t ∧
      (𝐂 (sideEO Cat ws0 D so))[m]? = some (𝐘 (D.drop t) ++ 𝐀 so) := by
  cases so with
  | none => simp [sideKeysO] at hk
  | some b =>
    obtain ⟨N,M⟩ := b
    have hi : 𝐂 (Cat.idPorts ws0 D) = [] :=
      List.eq_nil_of_length_eq_zero ((length_cctx _ _ _).trans (pvc_idPorts _))
    obtain ⟨t, ht, he, hx⟩ := cctx_transF_key Cat ws0 X i s M D 0 m key hk
    refine ⟨t, ht, by simpa using he, ?_⟩
    simp only [sideEO, sideTE, CExpr.cctx, List.map_nil, List.nil_append, List.append_nil, hi, CExpr.ctgt,
      List.getElem?_map, hx, Option.map_some]
    simp only [tgtPortsO, PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem cctx_layerE_key (i : ℕ) (D : List (ℕ × Bool)) (sR sL : Option (ℕ × ℕ)) (m : ℕ)
    (key : PlusVarKey) (hk : (layerKeys i D sR sL)[m]? = some key) :
    ∃ s t, t < D.length ∧ key = .trans i s t ∧
      (𝐂 (layerE Cat ws0 D sR sL))[m]? = some
        (𝐘 (D.drop t) ++ 𝐀 (if s then sR else sL) ++ (if s then 𝐀 sL else [])) := by
  have hi : ∀ qs, 𝐂 (Cat.idPorts ws0 qs) = [] :=
    fun qs => List.eq_nil_of_length_eq_zero ((length_cctx _ _ _).trans (pvc_idPorts _))
  have e : (𝐂 (sideEO Cat ws0 D sL)).length = (sideKeysO i false D sL).length := by
    rw [length_cctx, ← nVars_eq_varCount]
    exact varKinds_length_sideEO Cat ws0 i false D sL
  simp only [layerE, CExpr.cctx, hi, List.map_nil, List.nil_append, List.append_nil, ctgt_idPorts]
  rw [layerKeys] at hk
  by_cases hm : m < (sideKeysO i false D sL).length
  · rw [List.getElem?_append_left hm] at hk
    obtain ⟨t, ht, he, hx⟩ := cctx_side_key Cat ws0 X i false D sL m key hk
    refine ⟨false, t, ht, he, ?_⟩
    rw [List.getElem?_append_left (by omega), hx]
    simp
  · rw [List.getElem?_append_right (by omega)] at hk
    obtain ⟨t, ht, he, hx⟩ := cctx_side_key Cat ws0 X i true D sR _ key hk
    refine ⟨true, t, ht, he, ?_⟩
    rw [List.getElem?_append_right (by omega), e, List.getElem?_map, hx]
    rfl

/-- The variable of a side is in the first layer. The input and output
identities and the outer bends supply no variables. -/
theorem cctx_rot_layer_key (i : ℕ) (c₁ : List Item) (sR sL : Option (ℕ × ℕ))
    (PQ Z : List (ℕ × Bool)) (xJ : CExpr P.R.signature) (m : ℕ) (key : PlusVarKey)
    (hk : (layerKeys i (dualPorts (𝐏 c₁)) sR sL)[m]? = some key) :
    ∃ s t, t < (dualPorts (𝐏 c₁)).length ∧ key = .trans i s t ∧
      (𝐂 (.comp (.tensor (Cat.idPorts ws0 PQ) (Cat.cupPorts ws0 (dualPorts (𝐏 c₁))))
        (.comp (.tensor (layerE Cat ws0 (dualPorts (𝐏 c₁)) sR sL) (Cat.idPorts ws0 (𝐏 c₁)))
          (.comp (.tensor (Cat.idPorts ws0 (dualPorts (𝐏 c₁))) (.tensor xJ (Cat.idPorts ws0 (𝐏 c₁))))
            (.tensor (Cat.capPorts ws0 (𝐏 c₁)) (Cat.idPorts ws0 Z))))))[m]? =
          some (𝐘 ((dualPorts (𝐏 c₁)).drop t) ++ 𝐀 (if s then sR else sL) ++
            (if s then 𝐀 sL else []) ++ 𝐘 (𝐏 c₁)) := by
  obtain ⟨s,t,ht,he,hx⟩ := cctx_layerE_key Cat ws0 X i _ sR sL m key hk
  refine ⟨s,t,ht,he,?_⟩
  have hi : ∀ qs, 𝐂 (Cat.idPorts ws0 qs) = [] :=
    fun qs => List.eq_nil_of_length_eq_zero ((length_cctx _ _ _).trans (pvc_idPorts _))
  have hu : ∀ qs, 𝐂 (Cat.cupPorts ws0 qs) = [] :=
    fun qs => List.eq_nil_of_length_eq_zero ((length_cctx _ _ _).trans (pvc_cupPorts _))
  have hm := (List.getElem?_eq_some_iff.mp hx).1
  simp only [CExpr.cctx, hi, hu, List.map_nil, List.nil_append, List.append_nil, ctgt_idPorts]
  rw [List.getElem?_append_left (by simpa only [List.length_map] using hm), List.getElem?_map, hx]
  rfl

include hσ in
/-- The context of any variable in the layer of the sides in the expansion
has the permutation of the dual of the corresponding prefix of the wraps. -/
theorem wordPerm_rot_layer (i : ℕ) (c₁ : List Item) (sR sL : Option (ℕ × ℕ))
    (PQ Z : List (ℕ × Bool)) (xJ : CExpr P.R.signature) (m : ℕ) (key : PlusVarKey)
    (hR : wordPerm σ (𝐀 sR) = 1) (hL : wordPerm σ (𝐀 sL) = 1)
    (hk : (layerKeys i (dualPorts (𝐏 c₁)) sR sL)[m]? = some key) :
    ∃ s t, t < (dualPorts (𝐏 c₁)).length ∧ key = .trans i s t ∧
      wordPerm σ ((𝐂 (.comp (.tensor (Cat.idPorts ws0 PQ) (Cat.cupPorts ws0 (dualPorts (𝐏 c₁))))
        (.comp (.tensor (layerE Cat ws0 (dualPorts (𝐏 c₁)) sR sL) (Cat.idPorts ws0 (𝐏 c₁)))
          (.comp (.tensor (Cat.idPorts ws0 (dualPorts (𝐏 c₁))) (.tensor xJ (Cat.idPorts ws0 (𝐏 c₁))))
            (.tensor (Cat.capPorts ws0 (𝐏 c₁)) (Cat.idPorts ws0 Z)))))).getD m []) =
        wordPerm σ (𝐘𝐝 ((𝐐 c₁).take t)) := by
  obtain ⟨s,t,ht,he,hx⟩ := cctx_rot_layer_key Cat ws0 X i c₁ sR sL PQ Z xJ m key hk
  refine ⟨s,t,ht,he,?_⟩
  rw [List.getD_eq_getElem?_getD, hx, Option.getD_some]
  refine wordPerm_rot_text_context Cat ws0 X σ hσ c₁ t _ _ ?_ ?_
  · cases s <;> simp [hL, hR]
  · cases s <;> simp [hL]

include hσ in
/-- The target of a side is empty or carries a single dual bank current. -/
theorem wordPerm_rot_side_tgt
    (hlet : ∀ M, Cat.bank M → (M, false) ∈ Cat.letters)
    (hbank : ∀ M, Cat.bank M → σ (X.letterOf (M, false)) = 1)
    {K : RecordKit} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i ji ja : ℕ}
    {Yf : Word} {cS cT : List Item} {o : Option (RotSide P)}
    (hspec : SideSpec Cat ws0 leg K i ji ja Yf (itemsWord ws0 cS) (itemsWord ws0 cT) o)
    (hw : RotSideWires o cS cT) : wordPerm σ (𝐀 (sideCurs o)) = 1 := by
  cases o with
  | none => simp [sideCurs, tgtPortsO, PlusCatalogue.pws]
  | some sp =>
    obtain ⟨a,b,N,_,_,_,hbk,_,_,_,hc⟩ := sideSpec_some_wires Cat hspec (hw.2 sp rfl)
    let M := Cat.trW (WordNode.dualWord Yf) N
    have hm : (M, true) ∈ Cat.letters := Cat.letters_dual _ (hlet M hbk)
    have hs : σ (X.letterOf (M, true)) = 1 := by
      simpa [hbank M hbk] using hσ (M,false)
    rw [hc]
    simp [tgtPortsO, PlusCatalogue.pws, portWordAt, Cat.word_leafAddr ws0 _ hm, hs, M]

end SymPlGH.Paper.Section14Record
