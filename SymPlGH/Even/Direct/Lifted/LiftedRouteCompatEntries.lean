module

public import SymPlGH.Even.Direct.Lifted.LiftedRouteCompatTD
public import SymPlGH.Even.Direct.Route.RouteSidesTyped
public import SymPlGH.Even.Direct.Lifted.Notation
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The carried entries of the route's typed datum

Lemma 14.34, read at the typed datum (Lemmas 14.34 and 14.37).

The carried entries of the nodes of the respelled terminal state of the route read decorated letters at variables of
the kinds of their letters: at a coupon node the output layer of its occurrence and its reads (`routeCoupon_entries`),
at an owner the carried positions of its recipe but the returns and its reads (`routeOwner_entries_kind`), and a
return of a circle the dual of the letter of its cut (`routeCuts_entries`). The entries of a coupon node and the reads
read the segments of the ports of the node (`carriedAt_seg`, `readsCarried_seg`); the carried positions of a recipe
are typed when the sides of its atoms are (`routeOwner_carried_typed`, at the admissible values of the twisted
leaves and the frames). The occurrences of the owners read the empty word (`routeOwner_occInputsEmpty`), so the
carried positions of an owner and its reads have distinct variables (`routeOwner_carried_uniq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The segments read by the carried entries -/

section Positions

variable (P : DecoProgram)

/-- **A decorated letter of a segment list lies in a segment of the list.** -/
theorem mem_letterRefs_seg : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (x : AccTerm × (ℕ × ℕ × Bool)),
    x ∈ letterRefs P l ms → ∃ s ∈ l, x.2.1 = s.1 ∧ x.2.2.2 = s.2.1
  | [], _, x, hx => by simp [letterRefs] at hx
  | _ :: _, [], x, hx => by simp [letterRefs] at hx
  | s :: l, m :: ms, x, hx => by
      rw [letterRefs_cons] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        exact ⟨s, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨s', hs', h⟩ := mem_letterRefs_seg l ms x hx
        exact ⟨s', List.mem_cons_of_mem _ hs', h⟩

/-- **A carried position of a reader layer reads a segment of its list.** -/
theorem carriedAt_seg (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) :
    ∀ e ∈ carriedAt P base l ms, ∃ s ∈ l, e.2.1.1 = s.1 ∧ e.2.1.2.2 = s.2.1 := by
  intro e he
  rw [carriedAt, List.mem_mapIdx] at he
  obtain ⟨j, hj, rfl⟩ := he
  exact mem_letterRefs_seg P l ms _ (List.getElem_mem hj)

variable (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ))

/-- **A carried position of a read layer reads a segment of a port of its row** when the read lies inside the
decorated letters of its port. -/
theorem layerCarried_seg (q0 : ℕ × Bool) (n : ℕ) : ∀ (base : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => q = q0 → n < (letterRefs P (segsQ q) ms).length) row mss →
    ∀ e ∈ layerCarried P segsQ q0 n base row mss, ∃ q ∈ row, ∃ s ∈ segsQ q, e.2.1.1 = s.1 ∧ e.2.1.2.2 = s.2.1
  | _, [], _, _, e, he => by simp [layerCarried] at he
  | _, _ :: _, [], h, _, _ => by cases h
  | base, q :: row, ms :: mss, .cons h t, e, he => by
      simp only [layerCarried, List.mem_append] at he
      rcases he with he | he
      · split_ifs at he with hq
        · obtain rfl := List.mem_singleton.mp he
          have hn := h hq
          have hmem : readRef P (segsQ q) ms n ∈ letterRefs P (segsQ q) ms := by
            unfold readRef
            rw [List.getD_eq_getElem _ _ hn]
            exact List.getElem_mem hn
          obtain ⟨s, hs, h1, h2⟩ := mem_letterRefs_seg P _ ms _ hmem
          exact ⟨q, List.mem_cons_self, s, hs, h1, h2⟩
        · simp at he
      · obtain ⟨q', hq', rest⟩ := layerCarried_seg q0 n _ row mss t e he
        exact ⟨q', List.mem_cons_of_mem _ hq', rest⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L} (ws : WordProgram) (letter : ℕ × Bool → Fin R.letters)
  (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm))
  (allP : List (StrandStart × (ℕ × ℕ × ℕ)))

/-- **A carried position of the reads of a node reads a segment of a port of its row** when every read lies inside
the decorated letters of its port. -/
theorem readsCarried_seg
    (hin : List.Forall₂ (fun q ms => ∀ st ∈ allP, readPort endOf st = q →
      (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length < (letterRefs P (segsQ q) ms).length) row mss) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature), (∀ st ∈ pieces, st ∈ allP) →
      ∀ e ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces c,
        ∃ q ∈ row, ∃ s ∈ segsQ q, e.2.1.1 = s.1 ∧ e.2.1.2.2 = s.2.1
  | [], _, _, e, he => by simp [readsCarried] at he
  | st :: rest, c, hsub, e, he => by
      by_cases hr : readPort endOf st ∈ row
      · simp only [readsCarried, hr, ↓reduceIte, List.mem_append] at he
        rcases he with he | he
        · exact layerCarried_seg P segsQ (readPort endOf st) _ _ row mss
            (hin.imp fun {q ms} h hq => h st (hsub st List.mem_cons_self) hq.symm) e he
        · exact readsCarried_seg hin rest _ (fun s hs => hsub s (List.mem_cons_of_mem _ hs)) e he
      · simp only [readsCarried, hr, ↓reduceIte] at he
        exact readsCarried_seg hin rest c (fun s hs => hsub s (List.mem_cons_of_mem _ hs)) e he

/-- **The ports of a row with one member per segment have at least the letters of their words** when their ribbons
carry their segments. -/
theorem portWord_le_letterRefs (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) :
    ∀ {row : List (ℕ × Bool)} {mss : List (List AccTerm)},
      (∀ q ∈ row, segDecoWord P (segs (addr q.1)) = P.word (addr q.1)) →
      List.Forall₂ (fun q m => m.length = (portSegsAt segs addr q).length) row mss →
      List.Forall₂ (fun q ms => (portWordAt ws (portAt addr q)).length ≤
        (letterRefs P (portSegsAt segs addr q) ms).length) row mss
  | _, _, _, .nil => .nil
  | q :: _, m :: _, hrib, .cons h t => by
      refine .cons (le_of_eq ?_)
        (portWord_le_letterRefs segs hws (fun q' hq' => hrib q' (List.mem_cons_of_mem _ hq')) t)
      rw [length_letterRefs_segDecoWord P _ m h.symm]
      have hr := hrib q List.mem_cons_self
      have hw : (ws.word (addr q.1)).length = (P.word (addr q.1)).length := by rw [← hws, List.length_map]
      obtain ⟨e, b⟩ := q
      cases b
      · simp only [portSegsAt, portWordAt, portAt, Bool.false_eq_true, ↓reduceIte]
        rw [hr, hw]
      · simp only [portSegsAt, portWordAt, portAt, ↓reduceIte]
        rw [segDecoWord_dualSegs, List.length_map, List.length_reverse, hr, length_dualWord, hw]

end Positions

section RouteNodes

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
    Option (DecoSel (routeRd X) AccTerm))
  (TL : LiftedLetters RT (routeRd X).letters H) (lo : Letter → Fin (routeRd X).letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
  {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
  (pv pvO : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading (routeRd X))
  (untyped : Fin RT.letters → Fin (routeRd X).letters)
  (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (st : ℕ × ℕ → H × Fin (routeRd X).letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (inProgram outP : CExpr (routeRd X).signature → H)
  (wp : CExpr (routeRd X).signature → List ℕ)
  (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
    (routeEx X).letterOf (dualLetter a)])
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (Ds : DecoReading (routeRd X)) (ν : ℕ → H) (pl : H → ℕ × Bool → H)

open scoped Notation.𝒦 Notation.𝔇 Notation.𝔭 Notation.𝓷𝓽 Notation.𝒯 Notation.𝒲 Notation.calP Notation.𝓢 Notation.𝓐
  Notation.𝓡𝓐 Notation.𝓒 Notation.𝓔₀ Notation.𝓁 Notation.«𝑒» Notation.«𝑠» Notation.𝒸𝓌ₒ Notation.𝒸𝓋ₒ Notation.𝒸𝓌
  Notation.𝒸𝓋 Notation.𝓡 Notation.𝓦_lifted Notation.𝒜 Notation.𝒱 Notation.𝒞_lifted Notation.𝒸𝓁
set_option hygiene false in
local notation "𝓡ₑ" => rdTD TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount
  ((routeDeco X p).prog (respellState p)) κ
set_option hygiene false in
local notation "𝓦ₑ" => tdWordReader TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount
  ((routeDeco X p).prog (respellState p)) κ (routeEx X) ((routeDeco X p).words (respellState p)) wp outP
open scoped Notation.𝔑 Notation.𝒩 Notation.𝒮𝒩 Notation.𝔩 Notation.𝒞𝓡 Notation.𝒻𝒲 Notation.𝒩𝓘 Notation.𝒻𝒲𝓘 Notation.𝒻𝓜
  Notation.𝔐 Notation.ℭ Notation.𝒫𝒞 Notation.𝒫ℛ Notation.ℛ𝒟 Notation.𝒪 Notation.𝒮



/-! ## The carried entries at the route -/

/-- **The occurrences of the owners of the respelled state of the route read the empty word** (Lemma 14.34). -/
theorem routeOwner_occInputsEmpty {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p) :
    ∀ v ∈ (𝔭).1.2.2, ∀ r, v.1 = .inr r → OccInputsEmpty 𝓷𝓽 𝒲 𝓡𝓐 r := by
  intro v hv r hr c hc hl
  rw [routeDeco_word X hv hr (recipeTriples_addresses r c hc).1]
  exact hshapes.occEmpty_respell hT.wellFormed.recipes _ hv r hr c hc hl

/-- **The carried positions of an owner of the route and its reads have distinct variables** (Lemma 14.34): those of
its recipe, but the returns, are distinct below the variables of the recipe (its occurrences reading the empty word),
those of its reads distinct past them. -/
theorem routeOwner_carried_uniq {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (v : MacroVertex) (hv : v ∈ (𝔭).1.2.2) (recipe : Recipe) (hrc : v.1 = .inr recipe)
    (hW : WordsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 recipe)
    (hA : AtomsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X) TableOK recipe 0 0 [])
    (hsrc : recipe.segSrc 𝓢 𝓡𝓐 = []) :
    ∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, ∀ e' ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, e'.2.2 = e.2.2 → e' = e := by
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hR := routeOwner_occInputsEmpty X hT hshapes v hv recipe hrc
  have hl0 : ([] : List AccTerm).length = (recipe.segSrc 𝓢 𝓡𝓐).length := by rw [hsrc]; rfl
  have h1 := passCarriedR_nodup 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X) TableOK hws
    recipe 0 0 [] hR hW hA hl0
  have hrd := readsCarried_nodup 𝒫 (portSegsAt 𝓢 𝓐) 𝒲 𝓁 𝑒 𝓔₀ 𝓐 v.2
    (nodePortsOf 𝓷𝓽 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (𝔇).cutsAt (𝔇).segsAt 𝒸𝓌ₒ 𝒸𝓋ₒ (decoRd 𝓷𝓽 𝔇) 𝔭 v) 𝑠
    (nodeExprC 𝓷𝓽 𝒯 (𝔭).1.1 𝒲 𝓐 𝓡𝓐 (decoCapOf 𝓷𝓽 𝔇 𝔭) v)
  have hnv : nVars (nodeExprC 𝓷𝓽 𝒯 (𝔭).1.1 𝒲 𝓐 𝓡𝓐 (decoCapOf 𝓷𝓽 𝔇 𝔭) v) = nVars (recipeC 𝓷𝓽 𝒲 𝓡𝓐 𝓒 recipe) :=
    congrArg nVars (nodeExprC_owner 𝓷𝓽 𝒯 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (𝔇).cutsAt 𝔭 v recipe hrc)
  have hnd : (((𝒫ℛ v recipe) ++ ℛ𝒟 v).map fun e => e.2.2).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨h1, hrd.1, ?_⟩
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
    have h2 := (passCarried_vars 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X) 𝒫 (routeEx X) 𝒦 TableOK hws
      recipe 0 0 [] hW hA hl0 e (passCarriedR_sub 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) 𝒫 recipe 0 0 [] e he)).2
    have h3 := (le_of_eq hnv.symm).trans (hrd.2 e' he')
    omega
  exact fun e he e' he' hee => List.inj_on_of_nodup_map hnd he' he hee

/-- **The carried entries of a coupon node of the route read letters at variables of their kinds, on the segments
of its ports** (Lemma 14.34): the output layer of its occurrence reads the letters of the word of its row,
the readers of its reads the letters of their read letters. -/
theorem routeCoupon_entries {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (D : DecoReading (routeRd X)) :
    ∀ v ∈ (𝔭).1.2.2, ∀ l, v.1 = .inl l → ∀ e ∈ (𝒩 v).2.2.2,
      (∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
        (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some (some ((routeEx X).letterOf t'.1))) ∧
      ∃ q ∈ v.2, ∃ s ∈ portSegsAt 𝓢 𝓐 q, e.2.1.1 = s.1 ∧ e.2.1.2.2 = s.2.1 := by
  intro v hv l hl e he
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hrib : ∀ q ∈ v.2, segDecoWord 𝒫 (𝓢 (𝓐 q.1)) = (𝒫).word (𝓐 q.1) := fun q hq =>
    (routeDeco_laws X hT hprobes typed hlabels hLC).ribbons v hv q hq
  obtain ⟨hl1, k, hk, hin, hout, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
  have hpieces := routeDeco_readCuts X hT hprobes
  obtain ⟨kind, row⟩ := v
  obtain rfl : kind = .inl l := hl
  have hc : nodeExprC 𝓷𝓽 𝒯 (𝔭).1.1 𝒲 𝓐 𝓡𝓐 (decoCapOf 𝓷𝓽 𝔇 𝔭) (.inl l, row) = occExpr k := by
    simp [nodeExprC, nodeExpr, hl1, hk]
  have hmem := forall₂_couponMembers 𝓢 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) row
  have hK : CExpr.varKinds (𝒩 (.inl l, row)).1 = CExpr.varKinds (withReads 𝓁 𝑒 𝓔₀ 𝓐 row 𝑠 (occExpr k)) :=
    congrArg (fun c => CExpr.varKinds (withReads 𝓁 𝑒 𝓔₀ 𝓐 row 𝑠 c)) hc
  have he' : e ∈ carriedAt 𝒫 1 (row.flatMap (portSegsAt 𝓢 𝓐)) (couponMembers 𝓢 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) row).flatten ++
      readsCarried 𝒫 (portSegsAt 𝓢 𝓐) 𝒲 𝓁 𝑒 𝓔₀ 𝓐 row (couponMembers 𝓢 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) row) 𝑠
        (nodeExprC 𝓷𝓽 𝒯 (𝔭).1.1 𝒲 𝓐 𝓡𝓐 (decoCapOf 𝓷𝓽 𝔇 𝔭) (.inl l, row)) := he
  rcases List.mem_append.mp he' with he | he
  · rw [hK]
    have hlen := length_flatMap_of_forall₂ _ hmem
    obtain ⟨t', ht', hkd⟩ := carriedAt_refs 𝒫 (⟨(routeEx X).letterOf, D.start, D.decoVal⟩ : DecoReading (routeRd X))
      1 _ _ hlen e he
    change ((segDecoWord 𝒫 (row.flatMap (portSegsAt 𝓢 𝓐))).map fun t => (routeEx X).letterOf t.1)[e.2.2 - 1]? =
      some ((routeEx X).letterOf t'.1) at hkd
    rw [segDecoWord_ports (routeEx X) 𝒫 𝒲 𝓢 𝓐 hws row hrib, ← hout] at hkd
    obtain ⟨hj, hkj⟩ := List.getElem?_eq_some_iff.mp hkd
    have h1 := (carriedAt_vars 𝒫 1 _ _ e he).1
    refine ⟨⟨t', ht', ?_⟩, ?_⟩
    · have e2 : e.2.2 = 1 + (e.2.2 - 1) := by omega
      rw [e2]
      exact (varKinds_coupon k hin _ _ _ _ _ _ (e.2.2 - 1) hj).trans (congrArg (fun a => some (some a)) hkj)
    · obtain ⟨s, hs, h2, h3⟩ := carriedAt_seg 𝒫 1 _ _ e he
      obtain ⟨q, hq, hs⟩ := List.mem_flatMap.mp hs
      exact ⟨q, hq, s, hs, h2, h3⟩
  · obtain ⟨t', ht', hk'⟩ := readsCarried_kinds 𝒫
      (⟨(routeEx X).letterOf, D.start, D.decoVal⟩ : DecoReading (routeRd X)) (portSegsAt 𝓢 𝓐) 𝒲 (routeEx X)
      𝓁 𝑒 𝓔₀ 𝓐 row _ (fun _ => 1)
      (forall₂_and (forall₂_flip_length hmem) (forall₂_portLetters (routeDeco X p) 𝔭 (routeEx X)
        (⟨(routeEx X).letterOf, D.start, D.decoVal⟩ : DecoReading (routeRd X)) rfl (fun _ => 1) hrib hmem))
      𝑠 _ (fun st hst _ => hpieces st hst) e he
    refine ⟨⟨t', ht', hk'⟩, ?_⟩
    have hin' := readsInPorts_of_readCut 𝒫 (routeEx X) (portSegsAt 𝓢 𝓐) 𝒲 𝓁 𝑒 𝓐 𝑠 row
      (couponMembers 𝓢 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) row) (fun st hst _ => hpieces st hst)
      (portWord_le_letterRefs 𝒫 𝒲 𝓐 𝓢 hws hrib hmem)
    exact readsCarried_seg 𝒫 (portSegsAt 𝓢 𝓐) 𝒲 𝓁 𝑒 𝓔₀ 𝓐 row _ 𝑠 hin' 𝑠 _ (fun _ h => h) e he

/-- **The carried entries of an owner of the route read letters at variables of their kinds**
(Section 12): the carried positions of its recipe but the returns the letters of their decorated letters, its reads
the letters of their read letters; the reads read the segments of its ports. -/
theorem routeOwner_entries_kind {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (D : DecoReading (routeRd X))
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (v : MacroVertex) (hv : v ∈ (𝔭).1.2.2) (recipe : Recipe) (hrc : v.1 = .inr recipe)
    (hW : WordsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 recipe)
    (hA : AtomsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X) TableOK recipe 0 0 [])
    (hsrc : recipe.segSrc 𝓢 𝓡𝓐 = [])
    (htgt : (recipe.segTgt 𝓢 𝓡𝓐).map segKey = (v.2.flatMap (portSegsAt 𝓢 𝓐)).map segKey) :
    (∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, ∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
      (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some (some ((routeEx X).letterOf t'.1))) ∧
    (∀ e ∈ ℛ𝒟 v, ∃ q ∈ v.2, ∃ s ∈ portSegsAt 𝓢 𝓐 q, e.2.1.1 = s.1 ∧ e.2.1.2.2 = s.2.1) ∧
    ∀ q ∈ 𝒫𝒞 v recipe, ∃ u, (decoWordAt 𝒫 q.1.2.1.1 q.1.2.1.2.2)[q.1.2.1.2.1]? = some u ∧
      (CExpr.varKinds (𝒩 v).1)[q.1.2.2]? = some (some ((routeEx X).letterOf (dualLetter u.1))) := by
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hrib : ∀ q ∈ v.2, segDecoWord 𝒫 (𝓢 (𝓐 q.1)) = (𝒫).word (𝓐 q.1) := fun q hq =>
    (routeDeco_laws X hT hprobes typed hlabels hLC).ribbons v hv q hq
  have hpieces := routeDeco_readCuts X hT hprobes
  have hl0 : ([] : List AccTerm).length = (recipe.segSrc 𝓢 𝓡𝓐).length := by rw [hsrc]; rfl
  have hC := nodeExprC_owner 𝓷𝓽 𝒯 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (𝔇).cutsAt 𝔭 v recipe hrc
  have hK : CExpr.varKinds (𝒩 v).1 = CExpr.varKinds (withReads 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 (recipeC 𝓷𝓽 𝒲 𝓡𝓐 𝓒 recipe)) :=
    congrArg (fun c => CExpr.varKinds (withReads 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 c)) hC
  obtain ⟨tail, htail⟩ := varKinds_withReads 𝓁 𝑒 𝓔₀ 𝓐 v.2 𝑠 (recipeC 𝓷𝓽 𝒲 𝓡𝓐 𝓒 recipe)
  have hmem := forall₂_ownerMembers 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X) 𝒫 (routeEx X) 𝒦 TableOK
    𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) recipe v.2 hW hA hsrc htgt
  have hports : nodePortsOf 𝓷𝓽 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (𝔇).cutsAt (𝔇).segsAt 𝒸𝓌ₒ 𝒸𝓋ₒ (decoRd 𝓷𝓽 𝔇) 𝔭 v =
      ownerMembers 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) recipe v.2 := by
    obtain ⟨kind, row⟩ := v
    obtain rfl : kind = .inr recipe := hrc
    rfl
  have hRD : ∀ e ∈ ℛ𝒟 v, e ∈ readsCarried 𝒫 (portSegsAt 𝓢 𝓐) 𝒲 𝓁 𝑒 𝓔₀ 𝓐 v.2
      (ownerMembers 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) recipe v.2) 𝑠
      (nodeExprC 𝓷𝓽 𝒯 (𝔭).1.1 𝒲 𝓐 𝓡𝓐 (decoCapOf 𝓷𝓽 𝔇 𝔭) v) := by
    intro e he
    have he' : e ∈ readsCarried 𝒫 (portSegsAt 𝓢 𝓐) 𝒲 𝓁 𝑒 𝓔₀ 𝓐 v.2
        (nodePortsOf 𝓷𝓽 (𝔇).progOf (𝔇).addrOf (𝔇).raOf (𝔇).cutsAt (𝔇).segsAt 𝒸𝓌ₒ 𝒸𝓋ₒ (decoRd 𝓷𝓽 𝔇) 𝔭 v) 𝑠
        (nodeExprC 𝓷𝓽 𝒯 (𝔭).1.1 𝒲 𝓐 𝓡𝓐 (decoCapOf 𝓷𝓽 𝔇 𝔭) v) := he
    rwa [hports] at he'
  refine ⟨fun e he => ?_, fun e he => ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨t', ht', -, hk⟩ := passCarriedR_kinds 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v)
        (routeRail X) TableOK hws (⟨(routeEx X).letterOf, D.start, D.decoVal⟩ : DecoReading (routeRd X)) rfl
        (fun _ => rfl) recipe 0 0 [] hW hA hl0 e he
      have hlt := (passCarried_vars 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X) 𝒫 (routeEx X) 𝒦 TableOK
        hws recipe 0 0 [] hW hA hl0 e (passCarriedR_sub 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) 𝒫 recipe 0 0 [] e he)).2
      refine ⟨t', ht', ?_⟩
      rw [hK, htail]
      simp only [nVars, Nat.zero_add] at hlt
      rw [Nat.sub_zero] at hk
      exact (List.getElem?_append_left hlt).trans hk
    · obtain ⟨t', ht', hk⟩ := readsCarried_kinds 𝒫
        (⟨(routeEx X).letterOf, D.start, D.decoVal⟩ : DecoReading (routeRd X)) (portSegsAt 𝓢 𝓐) 𝒲 (routeEx X)
        𝓁 𝑒 𝓔₀ 𝓐 v.2 _ (fun _ => 1)
        (forall₂_and (forall₂_flip_length hmem) (forall₂_portLetters (routeDeco X p) 𝔭 (routeEx X)
          (⟨(routeEx X).letterOf, D.start, D.decoVal⟩ : DecoReading (routeRd X)) rfl (fun _ => 1) hrib hmem))
        𝑠 _ (fun st hst _ => hpieces st hst) e (hRD e he)
      exact ⟨t', ht', hk⟩
  · have hin' := readsInPorts_of_readCut 𝒫 (routeEx X) (portSegsAt 𝓢 𝓐) 𝒲 𝓁 𝑒 𝓐 𝑠 v.2
      (ownerMembers 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) 𝓐 (decoRd 𝓷𝓽 𝔇 𝔭) recipe v.2) (fun st hst _ => hpieces st hst)
      (portWord_le_letterRefs 𝒫 𝒲 𝓐 𝓢 hws hrib hmem)
    exact readsCarried_seg 𝒫 (portSegsAt 𝓢 𝓐) 𝒲 𝓁 𝑒 𝓔₀ 𝓐 v.2 _ 𝑠 hin' 𝑠 _ (fun _ h => h) e (hRD e he)
  · obtain ⟨u, hu, -, hk⟩ := passCuts_kinds 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X)
      TableOK letterCup hws (⟨(routeEx X).letterOf, D.start, D.decoVal⟩ : DecoReading (routeRd X)) rfl
      (fun _ => rfl) recipe 0 0 0 [] hW hA hl0 q hq
    have hlt := (passCarried_vars 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X) 𝒫 (routeEx X) 𝒦 TableOK
      hws recipe 0 0 [] hW hA hl0 q.1
      (passCuts_sub 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) 𝒫 (routeEx X) letterCup recipe 0 0 0 [] q hq)).2
    refine ⟨u, hu, ?_⟩
    rw [hK, htail]
    simp only [nVars, Nat.zero_add] at hlt
    rw [Nat.sub_zero] at hk
    exact (List.getElem?_append_left hlt).trans hk

/-- **The carried positions of an owner of the route, but the returns, are typed when the sides of its atoms are**
(Lemma 14.37; `passCarriedLL_typed`): read at the twisted leaves of the occurrences at a right lift `lam` and
the frames at their twists, admissible at a base. -/
theorem routeOwner_carried_typed {p : MacroState} (b : ℕ)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (v : MacroVertex) (recipe : Recipe)
    (hW : WordsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 recipe)
    (hA : AtomsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X) TableOK recipe 0 0 [])
    (hsrc : recipe.segSrc 𝓢 𝓡𝓐 = []) (lam : H)
    (hside : ∀ (leaf fr : ℕ → (𝓡).M), AdmShift 𝓡 𝒜 b lam (𝔑 v).1 leaf fr →
      SidesTypedLL TL lo tl loT hτ pv D₀ untyped hcount 𝒫 κ st 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) outP pl
        (AccTerm.eval leaf fr) lam recipe 0 0 []) :
    ∀ e ∈ 𝒫ℛ v recipe, ∃ u, TypesPort TL lo st (fun h => (pv h).right) 𝒫 (e.2.1.1, e.2.1.2.2) u := by
  intro e he
  have hl0 : ([] : List AccTerm).length = (recipe.segSrc 𝓢 𝓡𝓐).length := by rw [hsrc]; rfl
  let leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H :=
    fun i => ⟨1, varTwist TL ((CExpr.occLifts outP lam (𝔑 v).1).getD i none)⟩
  let fr₀ : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H := fun j => ⟨1, ν j⟩
  have hAd : AdmShift 𝓡 𝒜 b lam (𝔑 v).1 leaf (fun j => fr₀ (j + b)) := ⟨fr₀, ⟨fun _ _ => rfl, fun _ => rfl⟩, rfl⟩
  have hS := hside leaf _ hAd
  rw [← map_fst_passCarriedLL 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) 𝓡 𝒫 outP pl lam recipe 0 0 []] at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  obtain ⟨l₀, -, hT⟩ := passCarriedLL_typed TL lo tl loT hτ pv D₀ untyped hcount 𝒫 κ st 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
    outP pl (tabVOf 𝔭 v) (routeRail X) (routeEx X) 𝒦 TableOK _ lam recipe 0 0 [] hW hA hl0 hS q hq
  exact ⟨_, hT⟩

/-- **The route's typed oracle reads a compatible turn tuple from the carried positions, at the entries**: as
`compatZ_routeE`, from `compatZ_route_ofCarried`, at admissible values reading a tuple at the lift one at which the
carried positions of the compiled state hold (`hC`). -/
theorem compatZ_routeE_ofCarried [RT.PrincipalReaders]
    {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hnd : ((stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
      (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
      (respellState p)).flatMap Prod.fst).Nodup)
    (hperm : ∀ v ∈ (respellState p).1.2.2, PermsL inProgram outP (nodeExprReadsC (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) v))
    (hlo : lo = (routeEx X).letterOf)
    (htabs : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (I : TDInputs TL lo tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ st)
    (sm : Fin (routeRd X).letters → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (hsideH : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH TL lo st (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [])
    (hcoupon : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀ l,
      v.1 = .inl l → (𝓷𝓽).listOne l = false ∧
      ∃ k, (𝓷𝓽).occNode l (rowWord 𝒲 (𝓐) v.2) = some k ∧ (routeRd X).signature.input k = [] ∧
        (routeRd X).signature.output k = (rowWord 𝒲 (𝓐) v.2).map (routeEx X).letterOf ∧ 𝒦 k = false ∧
        (∀ ρ g (τ : TSel (routeRd X).readerCount), TSel.letters τ = (routeRd X).signature.input k →
          (couponOutL ρ k g τ).length = ((routeRd X).signature.output k).length) ∧
        (∀ a ∈ (routeRd X).signature.output k, sm a = false) ∧
        ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 →
          (AdmShift 𝓡 𝒜 b) ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) leaf fr →
          𝒱 ρ leaf (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y →
          (∀ e ∈ carriedAt 𝒫 1 (v.2.flatMap (portSegsAt (𝓢) (𝓐)))
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).flatten ++
              readsCarried 𝒫 (portSegsAt (𝓢) (𝓐)) 𝒲 𝓁 𝑒 𝓔₀ (𝓐) v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) 𝑠 (occExpr k),
            𝒞 ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) →
          ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
            y = (yk :: yo) ++ (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y ∧
            SlotsOf (ls := (routeRd X).signature.output k) yo
              (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)) ∧
            ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) ((routeRd X).signature.output k)
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                  (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)))
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) ((tabVOf 𝔭 v)) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hownerS : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y))
    (hyp : StepHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 𝓦 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀
      𝓐 𝒸𝓁 𝒱 𝒞)
    (capN : CapsRead (routeEx X) 𝒲 letterCup 𝓐 ((𝔭).1.2.2.flatMap (·.2)))
    (hag : AgreeAllL TL outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐 ((routeDeco X p).entOf 𝔭) 𝒸𝓁
      (decoRd 𝓷𝓽 𝔇 𝔭)
      (𝔭).1.ribbonNames.length (𝒮𝒩))
    (Tm : List (ℕ × DecoSel (routeRd X) ℕ)) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      nodeO leaf fr (𝒻𝒲) k)
    (hTyped : TypedRefsLM TL lo hτ pv pvO 𝒫 st Tm
      (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡))
      (𝒞𝓡))
    (hcc : ∀ k < nWord (𝒞𝓡),
      CupCapFollows TL lo 𝒫 (routeEx X) 𝒲 wp outP
        (keyNodeL outP 1 (𝒞𝓡) k).1
        (keyNodeL outP 1 (𝒞𝓡) k).2 ((Tm.lookup k).getD (.lit [])))
    (y : List (Fin d))
    (hA : 𝒜 1 (𝒞𝓡) leaf fr)
    (hR : 𝒱 1 leaf (𝒞𝓡) y)
    (hC : ∀ e ∈ (𝒻𝒲).2.2.2, 𝒞 1 (𝒞𝓡) y e.2.1 e.2.2 (e.1.eval leaf fr)) :
    TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) [] ∧
    ∀ (iv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M → SelWord RT)
      (U : SelWord RT → TSel (routeRd X).readerCount),
    (∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
        (routeTable X (routeTyping X)).transportLabel 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) →
    TL.FlowInputsL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
      (routeTable X (routeTyping X)).transportLabel
      (fun j => U (nodeOL 𝓡 outP iv 1 leaf fr (𝒻𝒲𝓘) j)) 1 (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) 0 [] := by
  subst hlo
  have hwv : ∀ (lam : H) (a : ℕ) (σ : DecoSel (routeRd X) (𝓡ₑ).M),
      𝓦ₑ lam (.cap (a, false)) σ = (𝓡ₑ).den 𝒫 (capLiftR outP lam (a, true) : H) σ := fun lam a σ => by
    show (𝓡ₑ).den 𝒫 (cupCapLift (H := H) outP lam (.cap (a, false)) : H) σ = _
    rw [cupCapLift_cap_false TL (routeEx X) 𝒲 outP hyp.outPerm I.mate]
    rfl
  have hside : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
    recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡ₑ).M),
      AdmShift 𝓡ₑ 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedLL TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ st 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) outP
        (capLiftR outP) (AccTerm.eval leaf fr) (𝔩 v.2) recipe 0 0 [] :=
    fun b v hv hB recipe hrc leaf fr hA => sidesTypedLL_at TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ
      st (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) outP rfl hyp.outPerm leaf fr recipe (𝔩 v.2) 0 0 []
      (hsideH b v hv hB recipe hrc leaf fr hA)
  exact compatZ_route_ofCarried (X := X) (tabVOf := tabVOf) (TL := TL) (lo := (routeEx X).letterOf) (tl := tl)
    (loT := loT) (hτ := hτ) (pv := pv) (pvO := pvO) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ)
    (st := st) (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup)
    (couponOutL := couponOutL) (tabC := tabC) (tabF := tabF) (ν := ν) (pl := pl) hT hprobes typed hlabels hLC hcapR
    couponLettersL hnd hperm htabs I hwv sm TableOK hside hcoupon howner hownerS hyp capN hag Tm leaf fr hTm hTyped hcc
    y hA hR hC

/-- **The route's typed oracle reads a compatible turn tuple on `Z_*`, its carried entries discharged**
(Lemmas 14.34 and 14.37): `compatZ_route` at the
letters of the expansion of the route and the starts of the reading `D₀`, when the nodes of the segments of the ports of
the respelled state are typed by some twist (`hPT`). The carried entries read letters at variables of their kinds
(`routeCoupon_entries`, `routeOwner_entries_kind`, the returns at the dual of the letter they read), their ports are
typed (the ports of the coupon nodes and the reads by `hPT`, the carried positions of a recipe by the typed sides of its
atoms, `routeOwner_carried_typed`, a return at the segment of its cut, `passCuts_pair`), and the entries of an owner
have distinct variables (`routeOwner_carried_uniq`). The read caps sit at their lifts (`cupCapLift_cap_false`), and the
sides of the atoms, read at the lifts of the cap halves, are typed when they are typed at the twists of the members
(`sidesTypedLL_at`). The inputs of the transports pass through as in `compatZ_route`. The carried positions of the
compiled state hold there as well (the last conjunct); from them the compatibility and the inputs follow
(`compatZ_routeE_ofCarried`). -/
theorem compatZ_routeE [RT.PrincipalReaders] {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p)
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (hTin : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1))[j]? = some s →
      segInFresh (routeTableSide X).NT ((routeDeco X p).segsAt (respellState p)) c.1
        ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j = true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
        ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hnd : ((stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (decoNodePorts (routeTableSide X).NT (routeDeco X p))
      (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
      (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
      (respellState p)).flatMap Prod.fst).Nodup)
    (hperm : ∀ v ∈ (respellState p).1.2.2, PermsL inProgram outP (nodeExprReadsC (routeEx X) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p) v))
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (hlo : lo = (routeEx X).letterOf)
    (hPT : ∀ v ∈ (𝔭).1.2.2, ∀ q ∈ v.2, ∀ s ∈ portSegsAt 𝓢 𝓐 q,
      ∃ u, TypesNode TL lo st (fun h => (pv h).right) 𝒫 s.1 u)
    (hStC : ∀ v ∈ (𝔭).1.2.2, ∀ l, v.1 = .inl l → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X
      p)) 𝔭 v b → ∀ leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H,
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝒩 v).1 leaf fr → ∀ s ∈ (𝔐 v).1, ∀ e ∈ (𝒩 v).2.2.2, e.2.2 = s.2 →
        ∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
        (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some (some (lo t'.1)) ∧ t'.2.1 = s.1 ∧
          e.1.eval leaf fr * decoPairU hτ.act hτ.mul pv t' = 1)
    (htabs : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup tabC tabF 𝒪 𝒮 (ℭ recipe))
    (hStO : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT
      (routeDeco X p)) 𝔭 v b →
      ∀ leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H,
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝒩 v).1 leaf fr →
      ∀ s ∈ (𝔐 v).1, ∀ e ∈ (𝒫ℛ v recipe) ++ ℛ𝒟 v, e.2.2 = s.2 →
        ∃ t', (decoWordAt 𝒫 e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
          (CExpr.varKinds (𝒩 v).1)[e.2.2]? = some (some (lo t'.1)) ∧ t'.2.1 = s.1 ∧
            e.1.eval leaf fr * decoPairU hτ.act hτ.mul pv t' = 1)
    (I : TDInputs TL lo tl loT hτ pv D₀ untyped ((routeDeco X p).prog (respellState p)) κ st)
    (sm : Fin (routeRd X).letters → Bool)
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (hsideH : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡).M),
      AdmShift 𝓡 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedH TL lo st (fun h => (pv h).right) 𝒫 (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v)
        (fun m => m.eval (fun i => (leaf i).right) (fun j => (fr j).right)) (𝔩 v.2) recipe 0 0 [])
    (hcoupon : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀ l,
      v.1 = .inl l → (𝓷𝓽).listOne l = false ∧
      ∃ k, (𝓷𝓽).occNode l (rowWord 𝒲 (𝓐) v.2) = some k ∧ (routeRd X).signature.input k = [] ∧
        (routeRd X).signature.output k = (rowWord 𝒲 (𝓐) v.2).map (routeEx X).letterOf ∧ 𝒦 k = false ∧
        (∀ ρ g (τ : TSel (routeRd X).readerCount), TSel.letters τ = (routeRd X).signature.input k →
          (couponOutL ρ k g τ).length = ((routeRd X).signature.output k).length) ∧
        (∀ a ∈ (routeRd X).signature.output k, sm a = false) ∧
        ∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 →
          (AdmShift 𝓡 𝒜 b) ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) leaf fr →
          𝒱 ρ leaf (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y →
          (∀ e ∈ carriedAt 𝒫 1 (v.2.flatMap (portSegsAt (𝓢) (𝓐)))
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2).flatten ++
              readsCarried 𝒫 (portSegsAt (𝓢) (𝓐)) 𝒲 𝓁 𝑒 𝓔₀ (𝓐) v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) 𝑠 (occExpr k),
            𝒞 ρ (withReads 𝓁 𝑒 𝓔₀ (𝓐) v.2 𝑠 (occExpr k)) y e.2.1 e.2.2 (e.1.eval leaf fr)) →
          ∃ (yk : Fin d) (yo : List (Fin d)) (Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d)),
            y = (yk :: yo) ++ (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y ∧
            SlotsOf (ls := (routeRd X).signature.output k) yo
              (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)) ∧
            ∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) ((routeRd X).signature.output k)
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2
                  (couponMembers (𝓢) (𝓐) ((decoRd 𝓷𝓽 𝔇 𝔭)) v.2) (AccTerm.eval leaf fr)))
    (howner : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe →
      WordsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) 𝒫 (routeEx X) 𝒦 recipe ∧
      AtomsOK 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) ((tabVOf 𝔭 v)) (routeRail X) TableOK recipe 0 0 [] ∧
      recipe.segSrc (𝓢) (𝓡𝓐) = [] ∧
      (recipe.segTgt (𝓢) (𝓡𝓐)).map segKey = (v.2.flatMap (portSegsAt (𝓢) (𝓐))).map segKey)
    (hownerS : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
      recipe, v.1 = .inr recipe →
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        OracleFitsL outP (turnCoords (routeEx X) letterCup 𝒲) (SelAlg.explicit RT) (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v))
          (TurnLettersL TL inProgram outP (routeEx X) 𝒲 letterCup) ρ (𝔑 v).1 0) ∧
      (∀ a ∈ sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe), sm a = false) ∧
      (∀ (ρ : H) (leaf fr : ℕ → (𝓡).M) (y : List (Fin d)), ρ = 𝔩 v.2 → (AdmShift 𝓡 𝒜 b) ρ (𝔑 v).1 leaf fr →
        𝒱 ρ leaf (𝔑 v).1 y →
        (∀ e ∈ 𝒫ℛ v recipe ++ ℛ𝒟 v, 𝒞 ρ (𝔑 v).1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        RecipeFlowsFL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF sm
            ((routeCutPairs X letterCup p v).map Prod.snd) 𝓷𝓽
            (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) 𝓡 𝒫 (addrLiftR outP) (AccTerm.eval leaf fr) y
            (nodeOL 𝓡 outP 𝓦 ρ leaf fr (𝔑 v)) ρ recipe 0 0 0 [] ∧
          nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe) ≤ y.length ∧
          sideLetters (routeEx X) 𝒲 (srcPorts (𝓡𝓐) recipe) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (srcPorts (𝓡𝓐) recipe) [] (AccTerm.eval leaf fr) = [] ∧
          sideDenL 𝓡 𝒫 outP (addrLiftR outP) (𝓢) ρ (tgtPorts (𝓡𝓐) recipe)
              (memOut 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) (𝓢) ((𝒸𝓌 v)) ((𝒸𝓋 v)) recipe 0 0 [])
              (AccTerm.eval leaf fr) =
            rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
              (AccTerm.eval leaf fr) ∧
          ∃ Y : StrandStart × (ℕ × ℕ × ℕ) → List (Fin d),
            (∀ st ∈ 𝑠, readPort 𝑒 st ∈ v.2 →
              (Y st).length =
                nVars (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2) ∧
              ReadsAtL 𝒲 sm (readLayer (S := (routeRd X).signature) 𝓔₀ (𝓐) (readPort 𝑒 st)
                  (readPieceOf 𝓁 𝑒 st) v.2)
                (Y st) (sideLetters (routeEx X) 𝒲 (tgtPorts (𝓡𝓐) recipe))
                (rowDenL 𝓡 𝒫 outP (𝓐) pl (fun e => segPairs (𝓢 (𝓐 e))) ρ v.2 (𝔑 v).2.1
                  (AccTerm.eval leaf fr))) ∧
            y = y.take (nVars (recipeC 𝓷𝓽 𝒲 (𝓡𝓐) (𝓒) recipe)) ++
              (𝑠.filter fun st => decide (readPort 𝑒 st ∈ v.2)).flatMap Y))
    (hyp : StepHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 𝓦 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀
      𝓐 𝒸𝓁 𝒱 𝒞)
    (hypL : LiveHypsL TL code act inProgram outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐
      ((routeDeco X p).entOf 𝔭) ((routeDeco X p).rrOf 𝔭) 𝒱 𝒞)
    (capN : CapsRead (routeEx X) 𝒲 letterCup 𝓐 ((𝔭).1.2.2.flatMap (·.2)))
    (hag : AgreeAllL TL outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐 ((routeDeco X p).entOf 𝔭) 𝒸𝓁
      (decoRd 𝓷𝓽 𝔇 𝔭)
      (𝔭).1.ribbonNames.length (𝒮𝒩))
    (hlv : LiveAllL TL outP (routeEx X) 𝒲 𝒫 𝓡 𝒜 pl ((routeDeco X p).segsOf 𝔭) 𝓔₀ 𝓐 ((routeDeco X p).entOf 𝔭) 𝒞
      (𝔭).1.ribbonNames.length (𝒮𝒩))
    (Tm : List (ℕ × DecoSel (routeRd X) ℕ)) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      nodeO leaf fr (𝒻𝒲) k)
    (hTyped : TypedRefsLM TL lo hτ pv pvO 𝒫 st Tm
      (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡))
      (𝒞𝓡))
    (hcc : ∀ k < nWord (𝒞𝓡),
      CupCapFollows TL lo 𝒫 (routeEx X) 𝒲 wp outP
        (keyNodeL outP 1 (𝒞𝓡) k).1
        (keyNodeL outP 1 (𝒞𝓡) k).2 ((Tm.lookup k).getD (.lit [])))
    (y t' : List (Fin d))
    (hA : 𝒜 1 (𝒞𝓡) leaf fr)
    (hR : 𝒱 1 leaf (𝒞𝓡) y)
    (hS : StartPrem (routeEx X) 𝒲 letterCup D₀
      (𝒻𝓜).2
      (𝒞𝓡) y t')
    (ht' : t'.length = nTurns (routeEx X) 𝒲 letterCup (𝒞𝓡))
    (hc' : TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y t' []) :
    TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabC tabF 1
      (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) [] ∧
    (∀ (iv : H → CExpr (routeRd X).signature → DecoSel (routeRd X) (𝓡).M → SelWord RT)
      (U : SelWord RT → TSel (routeRd X).readerCount),
    (∀ v ∈ (𝔭).1.2.2, ∀ b : ℕ, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b →
      ElimInputsOKL TL hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
        (routeTable X (routeTyping X)).transportLabel 𝓡 (AdmShift 𝓡 𝒜 b) 𝓦 iv U 𝒱 𝒞 (𝔩 v.2) (𝒩 v) (𝒩𝓘 v)) →
    TL.FlowInputsL hreaders code act inProgram outP (routeEx X) 𝒲 letterCup couponOutL 𝒦 tabF
      (routeTable X (routeTyping X)).transportLabel
      (fun j => U (nodeOL 𝓡 outP iv 1 leaf fr (𝒻𝒲𝓘) j)) 1 (𝒞𝓡) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL lo tl 𝒫)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) 𝒫 act κ))
        (tdOracleL TL lo hreaders 𝒫 (tableOracle Tm (fun m => (pvO m).left))
          (slotLiftsC TL (routeEx X) 𝒲 wp outP 1 (𝒞𝓡)))
        (𝒞𝓡) 0) 0 []) ∧
    ∀ e ∈ (𝒻𝒲).2.2.2, 𝒞 1 (𝒞𝓡) y e.2.1 e.2.2 (e.1.eval leaf fr) := by
  subst hlo
  have hwv : ∀ (lam : H) (a : ℕ) (σ : DecoSel (routeRd X) (𝓡ₑ).M),
      𝓦ₑ lam (.cap (a, false)) σ = (𝓡ₑ).den 𝒫 (capLiftR outP lam (a, true) : H) σ := fun lam a σ => by
    show (𝓡ₑ).den 𝒫 (cupCapLift (H := H) outP lam (.cap (a, false)) : H) σ = _
    rw [cupCapLift_cap_false TL (routeEx X) 𝒲 outP hyp.outPerm I.mate]
    rfl
  have hside : ∀ b : ℕ, ∀ v ∈ (𝔭).1.2.2, NodeBase (decoNodePorts (routeTableSide X).NT (routeDeco X p)) 𝔭 v b → ∀
    recipe, v.1 = .inr recipe → ∀ (leaf fr : ℕ → (𝓡ₑ).M),
      AdmShift 𝓡ₑ 𝒜 b (𝔩 v.2) (𝔑 v).1 leaf fr →
      SidesTypedLL TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ st 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) outP
        (capLiftR outP) (AccTerm.eval leaf fr) (𝔩 v.2) recipe 0 0 [] :=
    fun b v hv hB recipe hrc leaf fr hA => sidesTypedLL_at TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ
      st (routeEx X) 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) outP rfl hyp.outPerm leaf fr recipe (𝔩 v.2) 0 0 []
      (hsideH b v hv hB recipe hrc leaf fr hA)
  have hPort : ∀ v ∈ (𝔭).1.2.2, ∀ q ∈ v.2, ∀ s ∈ portSegsAt 𝓢 𝓐 q, ∀ n : ℕ, ∀ b : Bool, n = s.1 →
      ∃ u, TypesPort TL (routeEx X).letterOf st (fun h => (pv h).right) 𝒫 (n, b) u := by
    intro v hv q hq s hs n b hn
    rw [exists_typesPort_iff, hn]
    exact hPT v hv q hq s hs
  have hOwn : ∀ v ∈ (𝔭).1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ e ∈ 𝒫ℛ v recipe,
      ∃ u, TypesPort TL (routeEx X).letterOf st (fun h => (pv h).right) 𝒫 (e.2.1.1, e.2.1.2.2) u := by
    intro v hv recipe hrc e he
    obtain ⟨hW, hA, hsrc, -⟩ := howner v hv recipe hrc
    obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hv
    exact routeOwner_carried_typed (X := X) (tabVOf := tabVOf) (TL := TL) (lo := (routeEx X).letterOf) (tl := tl)
      (loT := loT) (hτ := hτ) (pv := pv) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (st := st)
      (outP := outP) (ν := ν) (pl := (capLiftR outP)) (nodeFrameBase (decoNodePorts (routeTableSide X).NT (routeDeco X
        p))
        𝔭 0 (𝔭).1.2.2 i) TableOK v recipe hW hA hsrc (𝔩 v.2) (hside _ v hv ⟨i, hi, hvi, rfl⟩ recipe hrc)
      e he
  refine compatZ_route (X := X) (tabVOf := tabVOf) (TL := TL) (lo := (routeEx X).letterOf) (tl := tl) (loT := loT)
    (hτ := hτ) (pv := pv) (pvO := pvO) (D₀ := D₀) (untyped := untyped) (hcount := hcount) (κ := κ) (st := st)
    (code := code) (hr := hr) (inProgram := inProgram) (outP := outP) (wp := wp) (letterCup := letterCup)
    (couponOutL := couponOutL) (tabC := tabC) (tabF := tabF) (Ds := D₀) (ν := ν) (pl := pl) hT hprobes typed
    hlabels hLC hshapes hcapR hTin couponLettersL hnd hperm hpos ?_ (fun _ _ => rfl) hStC htabs ?_ ?_ hStO ?_ I hwv sm
    TableOK hside hcoupon howner hownerS hyp hypL capN hag hlv Tm leaf fr hTm hTyped hcc y t' hA hR hS ht' hc'
  · intro v hv l hl e he
    obtain ⟨⟨t', ht', hk⟩, q, hq, s, hs, h1, -⟩ :=
      routeCoupon_entries X tabVOf hT hprobes typed hlabels hLC D₀ v hv l hl e he
    exact ⟨t', ht', hk, hPort v hv q hq s hs _ _ h1⟩
  · intro v hv recipe hrc e he
    obtain ⟨hW, hA, hsrc, htgt⟩ := howner v hv recipe hrc
    obtain ⟨hkind, hseg, -⟩ := routeOwner_entries_kind X tabVOf letterCup hT hprobes typed hlabels hLC D₀ TableOK v
      hv recipe hrc hW hA hsrc htgt
    obtain ⟨t', ht', hk⟩ := hkind e he
    refine ⟨t', ht', hk, ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact hOwn v hv recipe hrc e he
    · obtain ⟨q, hq, s, hs, h1, -⟩ := hseg e he
      exact hPort v hv q hq s hs _ _ h1
  · intro v hv recipe hrc
    obtain ⟨hW, hA, hsrc, -⟩ := howner v hv recipe hrc
    exact routeOwner_carried_uniq X tabVOf hT hshapes TableOK v hv recipe hrc hW hA hsrc
  · intro v hv recipe hrc q hq u hu
    obtain ⟨hW, hA, hsrc, htgt⟩ := howner v hv recipe hrc
    obtain ⟨-, -, hcut⟩ := routeOwner_entries_kind X tabVOf letterCup hT hprobes typed hlabels hLC D₀ TableOK v
      hv recipe hrc hW hA hsrc htgt
    obtain ⟨u', hu', hk⟩ := hcut q hq
    rw [hu] at hu'
    obtain rfl := Option.some.inj hu'
    refine ⟨hk, ?_⟩
    obtain ⟨e, he, -, h1, -⟩ := passCuts_pair 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) (𝒸𝓌 v) (𝒸𝓋 v) letterCup recipe 0 0 0 [] q hq
    have ht := (exists_typesPort_iff TL (routeEx X).letterOf st (fun h => (pv h).right) 𝒫 _ _).mp
      (hOwn v hv recipe hrc e he)
    rw [h1] at ht
    exact (exists_typesPort_iff TL (routeEx X).letterOf st (fun h => (pv h).right) 𝒫 _ _).mpr ht

end RouteNodes

end SymPlGH.Record.Direct
