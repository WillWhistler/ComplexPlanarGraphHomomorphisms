module

public import SymPlGH.Paper.Section14PlusWrapColourFree
public import SymPlGH.Paper.Section14PlusKeyDiscOn

/-!
# The readers of the cup of a wrap by one letter at a key are off the colour turns, at a closed text

As `plusKey_wrap1_colourFree` of `Section14PlusWrapColourFree`, at a closed text `t : ClosedTextOn X ws c` over the
program of the record (the colour coordinates `plusColourCoords` of `c`): `plusKey_wrap1_colourFree_on`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)

set_option maxHeartbeats 4000000 in
/-- **The readers of the cup of a wrap by one letter at a key are off the colour turns** (Lemma 14.36, the colour
summands): at a key whose disc is the wrap `.wrap [] [x] (.ident [x]) da` by one old letter, standing in the closed
expression, the expression of the key is `plusWrap1E x ed` round the expansion `ed` of `da`; no reader slot of the
gate lies at a colour turn; and with the readers at the colour turns replaced, the expression of the key is the wrap
round `ed` with its readers at the shifted colour turns replaced. -/
theorem plusKey_wrap1_colourFree_on {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {x : Letter}
    (hk : k.1 = .wrap [] [x] (.ident [x]) da) (hold : x.1 ∈ (concreteCat X).oldNames)
    (hx : x ∈ (concreteCat X).letters) (hx' : dualLetter x ∈ (concreteCat X).letters)
    (d : PlusDiscAtDataOn X r₀ t) (hd : d.Valid hidt k) :
    ∃ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) ∧
        (⟨d.u, d.v, d.e⟩ : Σ u v, Expr (𝐔).signature u v) = ⟨[], _, plusWrap1E X (routeTyping X) (concExtra X) x ed⟩ ∧
        (∀ i ∈ readSlots (Expr.tensor (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x)),
          (𝐜𝐪 r₀) (i + 1 + d.o) = false) ∧
        (⟨d.u, d.v, dropReads (fun i => (𝐜𝐪 r₀) (i + d.o)) d.e⟩ : Σ u v, Expr (𝐔).signature u v) =
          ⟨[], _, plusWrap1E X (routeTyping X) (concExtra X) x
            (dropReads (fun i => (𝐜𝐪 r₀) (i + wrap1Off X x + d.o)) ed)⟩ := by
  have hfk : ∀ {Y : Word}, (concreteCat X).Listed (Y ++ dualStr (𝐊 r₀) Y) →
      (∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) → ∀ {j : ℕ} {a : Fin (𝐔).letters},
      a ∈ (Y ++ dualStr (𝐊 r₀) Y).map 𝐥𝐨 → (Expr.kindIdx t.E).getD j 0 = a.succ → (𝐜𝐪 r₀) j = false := by
    intro Y hl hold j a ha hk
    subst hws
    by_contra hc
    obtain ⟨a', ha', hc'⟩ := plusColourCoords_kind (Cat := concreteCat X) (r := r₀) (plusCatalogue_lettersApart X _ _)
      (plusCatalogue_wordsListed X _ _ r₀.program) t.hE (Bool.eq_true_of_not_eq_false hc)
    have e : a' = a := Fin.succ_injective _ (ha'.symm.trans hk)
    subst e
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rw [plus_colF_old X (hl b hb) (old_of_mem_pair X hold r₀ hb)] at hc'
    cases hc'
  have he := hd.1
  change CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
    (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀))) = _ at he
  have he2 := (congrArg (fun w => CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) w
    (flatten (concreteCat X) r₀.program (k.1.term (𝐊 r₀)))) hws).symm.trans he
  rw [hk] at he2
  obtain ⟨vd, ed, pd, hD, hE⟩ := plusWrap1_expand X (routeTyping X) (concExtra X) (concreteCat X) r₀.program x hx hx'
    da he2
  have hpl : (concreteCat X).Listed ([x] ++ dualStr (𝐊 r₀) [x]) := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · rw [List.mem_singleton.mp hb]; exact hx
    · rw [dualStr_eq] at hb
      simp only [WordNode.dualWord, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.mem_singleton] at hb
      rw [hb]; exact hx'
  have hold' : ∀ a ∈ [x], a.1 ∈ (concreteCat X).oldNames := by
    intro a ha; rw [List.mem_singleton.mp ha]; exact hold
  have hdisc := DiscAt.kindIdx_getD hd.2
  have hkE := congrArg (fun y : Σ u v, Expr (𝐔).signature u v => Expr.kindIdx y.2.2) hE
  have haE := congrArg (fun y : Σ u v, Expr (𝐔).signature u v => Expr.arity y.2.2) hE
  simp only at hkE haE
  have hfree : ∀ i ∈ readSlots (Expr.tensor (Expr.id (S := (𝐔).signature) [])
      (plusRC X (routeTyping X) (concExtra X) x)),
      (𝐜𝐪 r₀) (i + 1 + d.o) = false := by
    intro i hi
    obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨a, ha, hka⟩ := kindIdx_of_readSlots_getElem? _ hk0
    have haw : a ∈ ([x] ++ dualStr (𝐊 r₀) [x]).map 𝐥𝐨 := by
      have hrl : Expr.readLetters (Expr.tensor (Expr.id (S := (𝐔).signature) [])
          (plusRC X (routeTyping X) (concExtra X) x)) = ([x] ++ WordNode.dualWord [x]).map 𝐥𝐨 := by
        change Expr.readLetters (Expr.id (S := (𝐔).signature) []) ++ Expr.readLetters (readCup 𝐥𝐨 _ [x]) = _
        erw [readLetters_readCup 𝐥𝐨 (readSlots_letterCupOf _ _)]
        rfl
      rw [dualStr_eq, ← hrl]
      exact List.mem_of_getElem? ha
    have hlt : i + 1 < Expr.arity d.e := by
      rw [haE]
      have := readSlots_lt _ i hi
      show i + 1 < 1 + Expr.arity (Expr.tensor (Expr.id (S := (𝐔).signature) [])
        (plusRC X (routeTyping X) (concExtra X) x)) + _
      omega
    refine hfk hpl hold' haw ?_
    rw [hdisc.2 _ hlt, hkE]
    change (Expr.kindIdx (Expr.comp _ _)).getD _ 0 = _
    rw [kindIdx_comp_left _ _ (readSlots_lt _ i hi)]
    exact hka
  refine ⟨vd, ed, pd, by rw [hws]; exact hD, hE, hfree, ?_⟩
  refine (congrArg (fun y : Σ u v, Expr (𝐔).signature u v =>
    (⟨y.1, y.2.1, dropReads (fun i => (𝐜𝐪 r₀) (i + d.o)) y.2.2⟩ : Σ u v, Expr (𝐔).signature u v)) hE).trans ?_
  obtain ⟨Q', hQ', hdr⟩ := dropReads_plusWrap1E X x ed (fun i => (𝐜𝐪 r₀) (i + d.o)) (fun i hi => hfree i hi)
  rw [hdr]
  have hQe : Q' = fun i => (𝐜𝐪 r₀) (i + wrap1Off X x + d.o) := by
    funext i
    rw [hQ']
  rw [hQe]

end SymPlGH.Paper.Section14Record
