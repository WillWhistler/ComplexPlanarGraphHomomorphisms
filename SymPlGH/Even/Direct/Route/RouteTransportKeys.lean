module

public import SymPlGH.Even.Direct.Cut.CutWordNodes
public import SymPlGH.Even.Direct.Cut.CutInputsKeys
public import SymPlGH.Even.Direct.Cut.CutGraphInputsRead
public import SymPlGH.Even.Direct.Cut.CutItems
public import SymPlGH.Even.Direct.Route.RouteTablesFlow
public import SymPlGH.Even.Direct.TrackCarriedRoute
public import SymPlGH.Even.Direct.Route.RouteTableSide
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The keys of the transports of the compiled expression

Section 14 and Lemma 14.37.

Every transport of the compiled expression of a state sits at a key of the tracking elimination whose origin is the
word node of a transport coupon of an owner (`transportKey_finalKt`): the oracle values of the owner have a key there
(the table values of the transports are always defined), the inputs of the owner have a value there, so the origin is an
input origin, and the segment of the input there is the run of the source word of the coupon. At the respelled terminal
state of the route the source word of every transport coupon of an owner carries no rail (`routeTransport_src_rail`):
it is a travelling word of old letters followed by a current.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Keys

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

omit [Field K] [StarRing K] in
/-- **The inputs of the transports of an owner recipe are built along the recipes**, the members threaded as in
`passTurns`. -/
theorem recipeKeyed_passInputs (cw cv : ℕ → List AccTerm) :
    RecipeKeyed NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (fun r' o (s : ℕ × List AccTerm) =>
      passInputs NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv transportLabel r' o s.1 s.2) where
  comp f _ o s := ⟨s, (s.1 + nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f),
    memOut NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv f o s.1 s.2), rfl⟩
  tensor f g _ s := ⟨(s.1, armIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) f g s.1 s.2),
    (s.1 + nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f),
      s.2.drop (f.segSrc (Dd.segsAt p) (Dd.raOf p)).length), rfl⟩
  keys r' o s := passInputs_keys NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) cw cv transportLabel r' o
    s.1 s.2

omit [Field K] [StarRing K] in
/-- **The segments of the inputs of the transports of an owner recipe are built along the recipes**, at the keys of
its inputs. -/
theorem recipeKeyed_passInputSegs (vi : ℕ) (r : Recipe) :
    RecipeKeyed NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (fun r' o (_ : Unit) =>
      passInputSegs (R := R) NT Dd transportLabel rail p vi r r' o) where
  comp _ _ _ s := ⟨s, s, rfl⟩
  tensor _ _ _ s := ⟨s, s, rfl⟩
  keys r' o _ x hx := by
    have hm : x.1 ∈ (passInputSegs (R := R) NT Dd transportLabel rail p vi r r' o).map Prod.fst :=
      List.mem_map_of_mem hx
    rw [← keys_passInputs NT Dd transportLabel rail p (fun _ => []) (fun _ => []) vi r r' o 0 []] at hm
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
    rw [← hxy]
    exact passInputs_keys NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (fun _ => []) (fun _ => [])
      transportLabel r' o 0 [] y hy

omit [Field K] [StarRing K] in
/-- **The pieces of the inputs of the transports of an owner recipe are built along the recipes**, at the keys of the
segments of its inputs. -/
theorem recipeKeyed_passInputPieces :
    RecipeKeyed NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (fun r' o (_ : Unit) =>
      passInputPieces (R := R) NT Dd transportLabel p r' o) where
  comp _ _ _ s := ⟨s, s, rfl⟩
  tensor _ _ _ s := ⟨s, s, rfl⟩
  keys r' o _ x hx := by
    have hm : (x.1, rawPart x.2) ∈ (passInputPieces (R := R) NT Dd transportLabel p r' o).map
        (fun x => (x.1, rawPart x.2)) := List.mem_map_of_mem hx
    rw [passInputPieces_keys NT Dd transportLabel (fun _ => false) p 0 r' r' o] at hm
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
    rw [← (Prod.mk.inj hxy).1]
    exact (recipeKeyed_passInputSegs NT Dd transportLabel (fun _ => false) p 0 r').keys r' o () y hy

/-- **Every transport of the compiled expression sits at the input key of a transport coupon of an owner**
(Lemma 14.37), when the coupon vertices are not of list `1`: the key of its word node `k` of the owner `v`
is a key of the oracle values of `v` (the value of a transport is always defined, `routeTabVOf_transport`), so its
origin `.word v k` is the key of the word node in the tracking elimination (`nodeKeys_finalKt`); the inputs of the owner
have a value at `k` (an input origin), and the segment of the input there is the run of the source word of the
coupon. -/
theorem transportKey_finalKt (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ}
    {s₀ t₀ : ℕ × Bool}
    (hJ : WordNodeAt (finalKt X NT T Dd hpos transportLabel coreOf rail p).1 off (.table transportLabel s₀ t₀)) :
    ∃ v k r s' t', (off, KeyOrigin.word v k) ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1 ∧
      v < p.1.2.2.length ∧ (vertexAt p v).1 = .inr r ∧ Expr.coupon transportLabel s' t' ∈ leavesOf r ∧
      s₀ = (Dd.raOf p s', false) ∧ inputOrigin NT Dd transportLabel p (.word v k) = true ∧
      (passInputSegs (R := R) NT Dd transportLabel rail p v r r 0).lookup k =
        some (wordRun rail p v r s' (Dd.segsAt p (Dd.raOf p s')).length false false false) ∧
      (passInputPieces (R := R) NT Dd transportLabel p r 0).lookup k =
        some (.inr (Dd.raOf p s', true, 0, (Dd.segsAt p (Dd.raOf p s')).length, true)) := by
  rcases nodeKeys_finalKt X NT T Dd hpos transportLabel coreOf rail p hJ with
    ⟨v, k, hv, hJk, hi⟩ | ⟨q, P, hJ', -⟩ | ⟨q, P, hJ', -⟩ | ⟨q, P₀, P₁, hJ', -⟩ | ⟨w, hJ', -⟩
  · cases hvt : (vertexAt p v).1 with
    | inl c =>
        obtain ⟨w, hw⟩ := idNodes_couponVertex X NT T Dd p hvt (hcoupon _ (vertexAt_mem _ hv) c hvt) k _ hJk
        cases hw
    | inr r =>
        rcases wordNodeAt_owner X NT T Dd p hvt hJk with hJr | ⟨w, hw⟩
        · obtain ⟨e, o', he, hle, hJe, hF⟩ :=
            leaf_of_wordNodeAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r k _ hJr
          rcases wordNodeAt_leaf NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (ne_comp_of_mem_leavesOf he) hJe with
            ⟨w, hw⟩ | ⟨l', s', t', rfl, hl, hJt, hk'⟩ | ⟨w, -, hw, -⟩ | ⟨w, -, hw, -⟩
          · cases hw
          · cases hJt
            have hko : k = o' + inWords NT (Dd.words p) transportLabel (Dd.raOf p s') (Dd.raOf p t') := by omega
            subst hko
            -- the oracle values of the owner have a key at the transport
            have hkt : o' + inWords NT (Dd.words p) transportLabel (Dd.raOf p s') (Dd.raOf p t') ∈
                (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).map Prod.fst := by
              obtain ⟨u, hu⟩ := hF _ (recipeKeyed_passTurns NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p)
                (Dd.cutsAt p) (Dd.segsAt p)
                (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (vertexAt p v))
                (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (vertexAt p v))
                (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p
                  (vertexAt p v)) rail) 0 (0, [])
              dsimp only at hu
              simp only [Nat.zero_add] at hu
              rw [mem_map_fst_iff_lookup]
              simp only [decoTurnsOf, nodeTurnsOf, hvt]
              rw [hu]
              simp [passTurns, hl, routeTabVOf]
            have hmem := (hi (.word v (o' + inWords NT (Dd.words p) transportLabel (Dd.raOf p s') (Dd.raOf p t')))).mpr
              ⟨rfl, hkt⟩
            -- the inputs of the owner have a value at the transport
            have hin : inputOrigin NT Dd transportLabel p
                (.word v (o' + inWords NT (Dd.words p) transportLabel (Dd.raOf p s') (Dd.raOf p t'))) = true := by
              obtain ⟨u, hu⟩ := hF _ (recipeKeyed_passInputs NT Dd transportLabel p
                (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (vertexAt p v))
                (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p (vertexAt p v))) 0 (0, [])
              dsimp only at hu
              simp only [Nat.zero_add] at hu
              simp only [inputOrigin, decoInputsOf, hvt]
              rw [hu]
              simp [passInputs, hl]
            -- the segment of the input is the run of the source word
            have hseg : (passInputSegs (R := R) NT Dd transportLabel rail p v r r 0).lookup
                (o' + inWords NT (Dd.words p) transportLabel (Dd.raOf p s') (Dd.raOf p t')) =
                  some (wordRun rail p v r s' (Dd.segsAt p (Dd.raOf p s')).length false false false) := by
              obtain ⟨u, hu⟩ := hF _ (recipeKeyed_passInputSegs NT Dd transportLabel rail p v r) 0 ()
              simp only [Nat.zero_add] at hu
              rw [hu]
              simp [passInputSegs, hl]
            -- the piece of the input is the whole source word
            have hpc : (passInputPieces (R := R) NT Dd transportLabel p r 0).lookup
                (o' + inWords NT (Dd.words p) transportLabel (Dd.raOf p s') (Dd.raOf p t')) =
                  some (.inr (Dd.raOf p s', true, 0, (Dd.segsAt p (Dd.raOf p s')).length, true)) := by
              obtain ⟨u, hu⟩ := hF _ (recipeKeyed_passInputPieces NT Dd transportLabel p) 0 ()
              simp only [Nat.zero_add] at hu
              rw [hu]
              simp [passInputPieces, hl]
            exact ⟨v, _, r, s', t', hmem, hv, hvt, he, rfl, hin, hseg, hpc⟩
          · cases hw
          · cases hw
        · cases hw
  · cases hJ'
  · cases hJ'
  · cases hJ'
  · cases hJ'

end Keys

/-! ## The source words of the transports of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The source word of a transport coupon of an owner of the respelled terminal state of the route carries no rail**
(Section 14 and Lemma 14.34): the typing of the state survives the respelling (`MacroState.routeTyped_respell`), so the
source
word is a travelling word of old letters, off the rails (`routeRail_old`), followed by a current, off the rails
(`RouteTyping.cur_offRail`). -/
theorem routeTransport_src_rail {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) {v : ℕ} {r : Recipe} {s' t' : ℕ}
    (hv : v < (respellState p).1.2.2.length) (hr : (vertexAt (respellState p) v).1 = .inr r)
    (he : Expr.coupon (routeTable X (routeTyping X)).transportLabel s' t' ∈ leavesOf r) :
    ∀ j < ((respellState p).1.1.word s').length, routeRail X (Expr.letterOf (respellState p).1.1 (s', j)) = false := by
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  obtain ⟨Y, M, hY, hM, hw, -⟩ := (typed'.2.2.2 _ (vertexAt_mem _ hv) r hr _ (coupon_mem_recipeTriples he)).1 rfl
  intro j hj
  have hmem : Expr.letterOf (respellState p).1.1 (s', j) ∈ Y ++ [(M, false)] := by
    show ((respellState p).1.1.word s').getD j (0, false) ∈ Y ++ [(M, false)]
    rw [List.getD_eq_getElem _ _ hj, ← hw]
    exact List.getElem_mem hj
  rcases List.mem_append.mp hmem with h | h
  · exact routeRail_old X _ (hY _ h)
  · rw [List.mem_singleton.mp h]
    exact (routeTyping X).cur_offRail M hM

end Route

end CutGraph

end SymPlGH.Record.Direct
