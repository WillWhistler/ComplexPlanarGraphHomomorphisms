module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafLeafZero
public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedMatch
public import SymPlGH.Paper.Section14RecordMoveShadedLeafRunInvFinal

/-!
# The shaded doubled leaf whose closed tree vanishes (Lemma 14.9(b) with Lemma 14.22, proof of Lemma 14.23)

When the closed tree of the leaf has the value `0` at every labelling of its legs that reads their letters, the map
of `W` after the retirement vanishes (`OState.blMap_zero_of`), and with it the value of a state whose region or outer
content carries it (`Frame.value_zero_of`). When the box test returns `none` on the closed tree of the leaf, this is
the case (`SlAt.leaf_zero_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Vanishing sums -/

theorem sumVars_zero_sl (range : ℕ → ℕ) :
    ∀ (ns : List ℕ) (base : ℕ → ℕ), sumVars range ns (fun _ => (0 : ℂ)) base = 0
  | [], _ => rfl
  | n :: ns, base => by
    simp only [sumVars]
    exact Finset.sum_eq_zero fun a _ => sumVars_zero_sl range ns _

/-- **A frame whose integrand vanishes has the value `0`.** -/
theorem Frame.value_zero_of {D : Type} (Kt : OpenKit) (fr : Frame D)
    (h : ∀ κ ℓ : ℕ → ℕ, fr.integrand Kt κ ℓ = 0) (m₁ m₂ : ℕ) : fr.value Kt m₁ m₂ = 0 := by
  unfold Frame.value
  have e : (fun κ => sumVars (fr.ldim Kt) fr.legs (fun ℓ => fr.integrand Kt κ ℓ) (fun _ => 0)) = fun _ => 0 := by
    funext κ
    have e' : (fun ℓ => fr.integrand Kt κ ℓ) = fun _ => (0 : ℂ) := funext fun ℓ => h κ ℓ
    rw [e']
    exact sumVars_zero_sl _ _ _
  rw [e]
  exact sumVars_zero_sl _ _ _

theorem valid_of_fst_sl {dim : ℕ → ℕ} : ∀ {W W' : Word} {l : List ℕ}, W.map Prod.fst = W'.map Prod.fst →
    Valid dim W l → Valid dim W' l
  | [], [], _, _, h => h
  | [], _ :: _, _, he, _ => by simp at he
  | _ :: _, [], _, he, _ => by simp at he
  | a :: W, b :: W', l, he, h => by
    cases h with
    | cons h₁ h₂ =>
      simp only [List.map_cons, List.cons.injEq] at he
      exact List.Forall₂.cons (by rw [← he.1]; exact h₁) (valid_of_fst_sl he.2 h₂)

/-! ## The map of `W` after a vanishing retirement -/

section Map

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The map of `W` after the retirement of a vanishing closed tree is `0`.** -/
theorem OState.blMap_zero_of (S₀ : OState D) (pl : BBPlan D) (s : Bool) (Kt : OpenKit)
    (hnd : (S₀.blKc pl s).Nodup)
    (hZ : ∀ ℓ : ℕ → ℕ, Valid Kt.dim ((S₀.blK pl s).map S₀.ltr) ((S₀.blK pl s).map ℓ) →
      Valid Kt.dim ((pl.blD₁ s ++ pl.blD₂ s).map S₀.ltr) ((pl.blD₁ s ++ pl.blD₂ s).map ℓ) →
      ∑ c : Fin (Kt.strand s).q, (pl.blT s).val (Kt.strand s) c.val (fun _ => 0) ℓ *
        (S₀.blG pl Kt s).val (Kt.strand s) c.val (fun _ => 0) ℓ = 0)
    (R : List ℕ → ℂ) (nP : ℕ) (l : List ℕ) : S₀.blMap pl Kt s R nP l = 0 := by
  unfold OState.blMap retireMap
  rw [sumOver_congr Kt.dim _ (g := fun _ => (0 : ℂ)) fun k hk => ?_]
  · exact sumOver_zero' _ _
  refine mul_eq_zero_of_right _ ?_
  unfold closedStateOn
  split_ifs with hv
  swap
  · rfl
  unfold closedState
  set a := (l.drop nP).take (pl.blC₁ s).length with ha
  set b := (((l.drop nP).drop (pl.blC₁ s).length).take (pl.blC₂ s).length).reverse with hb
  have hkl : k.length = (S₀.blK pl s).length := by
    have := valid_length hk; simpa using this
  have hdrop : (k ++ a ++ b).drop (S₀.blK pl s).length = a ++ b := by
    rw [List.append_assoc, List.drop_left' hkl]
  rw [hdrop] at hv
  have hab : (a ++ b).length = (pl.blD₁ s ++ pl.blD₂ s).length := by
    have := valid_length hv; simpa using this
  set ℓ := assign (fun _ => 0) (S₀.blKc pl s) (k ++ a ++ b) with hℓ
  have hlen : (k ++ a ++ b).length = (S₀.blKc pl s).length := by
    unfold OState.blKc
    simp only [List.length_append] at hab ⊢
    omega
  have hm : (S₀.blKc pl s).map ℓ = k ++ a ++ b := map_assign _ _ _ hnd hlen
  have hm' : (S₀.blK pl s).map ℓ ++ (pl.blD₁ s ++ pl.blD₂ s).map ℓ = k ++ (a ++ b) := by
    rw [← List.map_append, ← List.append_assoc, ← List.append_assoc]
    exact hm
  obtain ⟨hK, hD⟩ := List.append_inj hm' (by rw [List.length_map, hkl])
  exact hZ ℓ (by rw [hK]; exact hk) (by rw [hD]; exact hv)

end Map

/-! ## The closed tree of the leaf on the state -/

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **A closed tree of the leaf that fails the box test vanishes on the state**: at every labelling of the block and
of the new legs of the graft at the corner of `u` that reads their letters, the sum over the colour of the root of
`blT` times `blG` is `0`. -/
theorem leaf_zero_state (laws : KitLaws Kt letters decs) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hT : DetachedTestSpec K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k)
    (hdep : ∀ o ∈ (r.slLeafTree d).readoutLeaves, o.2.2.2 ≤ (r.slProgram d).length)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = none)
    (dat : BLBase k.S₀ k.pl k.s) (ℓ : ℕ → ℕ)
    (hK : Valid Kt.dim ((k.S₀.blK k.pl k.s).map k.S₀.ltr) ((k.S₀.blK k.pl k.s).map ℓ))
    (hD : Valid Kt.dim ((k.pl.blD₁ k.s ++ k.pl.blD₂ k.s).map k.S₀.ltr) ((k.pl.blD₁ k.s ++ k.pl.blD₂ k.s).map ℓ)) :
    ∑ c : Fin (Kt.strand k.s).q, (k.pl.blT k.s).val (Kt.strand k.s) c.val (fun _ => 0) ℓ *
      (k.S₀.blG k.pl Kt k.s).val (Kt.strand k.s) c.val (fun _ => 0) ℓ = 0 := by
  have hrun := h.run
  have fresh := SLCase.Valid.fresh h.valid
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  have hcups := SLCase.Valid.cups_string h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move h.away
    (h.dart ▸ h.applies) laws dat fresh
  have hd0 := h.dart
  subst hd0
  set ws := r.slProgram (e y).val with hws
  obtain ⟨-, -, hlegs⟩ := SLCase.Valid.leaf_closed h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move h.away
    h.applies
  have hrl : readingLegs ws (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slTu₀ (e y).val).ritems =
      k.S₀.blK k.pl k.s ++ k.pl.blD₂ k.s ++ (k.pl.blD₁ k.s).reverse := by
    rw [RTree.readingLegs_ritems _ _ _ (sl_tu₀_fit hrun _), hlegs, dat.legs_closed inv fresh]
  have hstr : itemsString ws (r.slTu₀ (e y).val).contour =
      WordNode.dualWord ((k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse).map k.S₀.ltr ++
        WordNode.dualWord ((k.S₀.blK k.pl k.s).map k.S₀.ltr)) := by
    rw [← hcups, show itemsString ws (dualList (r.slTu₀ (e y).val).contour) =
      WordNode.dualWord (itemsString ws (r.slTu₀ (e y).val).contour) from itemsString_dual _ _,
      SymPlGH.Record.Direct.dualWord_dualWord]
  have hall : ∀ n ∈ k.S₀.blK k.pl k.s ++ k.pl.blD₂ k.s ++ (k.pl.blD₁ k.s).reverse,
      ℓ n < Kt.dim (k.S₀.ltr n).1 := by
    intro n hn
    simp only [List.mem_append, List.mem_reverse] at hn
    rcases hn with (hn | hn) | hn
    · exact forall_of_valid_map_sl hK n hn
    · exact forall_of_valid_map_sl hD n (List.mem_append_right _ hn)
    · exact forall_of_valid_map_sl hD n (List.mem_append_left _ hn)
  have e₁ : (k.pl.blC₁ k.s).map (fun n => (k.S₀.ltr n).1) = (k.pl.blD₁ k.s).map (fun n => (k.S₀.ltr n).1) := by
    have := congrArg (List.map Prod.fst) (fresh.letters_c₁ k.s)
    simpa [List.map_map, Function.comp_def, flipLetter] using this
  have e₂ : (k.pl.blC₂ k.s).map (fun n => (k.S₀.ltr n).1) = (k.pl.blD₂ k.s).map (fun n => (k.S₀.ltr n).1) := by
    have := congrArg (List.map Prod.fst) (fresh.letters_c₂ k.s)
    simpa [List.map_map, Function.comp_def, flipLetter] using this
  have hv : Valid Kt.dim (itemsString ws (r.slTu₀ (e y).val).contour)
      ((readingLegs ws (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ) := by
    rw [hrl]
    refine valid_of_fst_sl ?_ (valid_map_sb (ltr := k.S₀.ltr) hall)
    rw [hstr]
    simp only [dualWord_eq_map_flip, List.map_append, List.map_reverse, List.map_map, Function.comp_def,
      flipLetter, List.reverse_append, List.reverse_reverse]
    rw [e₁, e₂]
    simp only [List.append_assoc]
  exact (SLCase.Valid.leaf_zero h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move h.away h.applies laws h.on
    hT hdep hN ℓ hv).2

/-- **The final digon, read at its tip on the shore `R`, is the case `lyd`**: the normal form of the lift with a black
leaf petal whose two ends have degree two, the inner white faces kept, `W` replaced by the detached tree of the hub and
the closed tree of the leaf retired into the outer map. -/
theorem lyd_case (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) :
    ∃ (pl : BBPlan D) (move₁ : LeafAt ((st.liftAt c).blNorm y true).S ((st.liftAt c).blNorm y true).OuterP
        ((st.liftAt c).blNorm y true).markedP (((st.liftAt c).blNorm y true).blU pl true)),
      LYDCore ((st.liftAt c).blNorm y true) pl ∧ BBFresh Kt ((st.liftAt c).blNorm y true) pl ∧
      k = ⟨(st.liftAt c).blNorm y true, pl, true, move₁, ((st.liftAt c).blNorm y true).whites,
        ((st.liftAt c).blNorm y true).lydPieces pl Kt,
        ((st.liftAt c).blNorm y true).lydOM pl Kt (move₁.cut ((st.liftAt c).blNorm y true).C)⟩ := by
  have hd0 := h.dart
  subst hd0
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h.valid h.den h.uinv h.applies
  obtain ⟨-, hks⟩ := SLCase.Valid.hub_root h.valid h.den h.uinv h.applies
  rw [hside] at hks
  have hd' := h.den
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have he1y : k.pl.e₁ = SymPlGH.Decision.Even.Open.facePerm st.S y := by
    apply e.injective; apply Fin.ext
    rw [he1, hF]
    show (if r.graph.shore.getD (e y).val false then r.graph.F (e y).val else (e y).val) = _
    have : r.graph.shore.getD (e y).val false = true := hside
    rw [this]; rfl
  have hfy : st.S.left (st.S.left (st.S.right y)) = st.S.right y := by
    apply e.injective; apply Fin.ext
    rw [hL, hL, hR]
    unfold DartCode.slFinal at hfin
    exact of_decide_eq_true hfin
  have h2 : st.S.left (st.S.left k.pl.e₁) = k.pl.e₁ := by
    rw [he1y]; show st.S.left (st.S.left (st.S.left (st.S.right y))) = st.S.left (st.S.right y)
    rw [hfy]
  have hv := h.valid
  cases hv with
  | lx pl he fresh move₁ dat => exact absurd hks Bool.noConfusion
  | lxo pl he fresh move₁ dat w L hWo => exact absurd hks Bool.noConfusion
  | ly pl he fresh move₁ dat => exact (LYCore.not_two inv dat.toLYCore h2).elim
  | lyo pl he fresh move₁ dat w L hWo => exact (LYCore.not_two inv dat h2).elim
  | lyd pl he fresh move₁ dat => exact ⟨pl, move₁, dat, fresh, rfl⟩

/-- **The state after the move vanishes when its map of `W` does**, away from the final digon: the value of the
state is `0` when the closed tree of the leaf vanishes on the state. -/
theorem value_zero_nonfinal (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false)
    (hZ : ∀ ℓ : ℕ → ℕ, Valid Kt.dim ((k.S₀.blK k.pl k.s).map k.S₀.ltr) ((k.S₀.blK k.pl k.s).map ℓ) →
      Valid Kt.dim ((k.pl.blD₁ k.s ++ k.pl.blD₂ k.s).map k.S₀.ltr) ((k.pl.blD₁ k.s ++ k.pl.blD₂ k.s).map ℓ) →
      ∑ c : Fin (Kt.strand k.s).q, (k.pl.blT k.s).val (Kt.strand k.s) c.val (fun _ => 0) ℓ *
        (k.S₀.blG k.pl Kt k.s).val (Kt.strand k.s) c.val (fun _ => 0) ℓ = 0)
    (m₁ m₂ : ℕ) : st.value Kt m₁ m₂ = 0 := by
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  have fresh := SLCase.Valid.fresh h.valid
  obtain ⟨-, ⟨ds', hps'⟩, -, -, hvalF⟩ := h.final_inl laws hcp hf
  have hdeg := sl_deg_of_final h.den (show r.graph.slFinal (e y).val = false by rw [h.dart]; exact hf)
  obtain ⟨a, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
  obtain ⟨hUs, -⟩ := SLCase.Valid.strip_uinv laws hcp h.uinv h.pieces h.spot h.black h.move h.away h.valid ⟨a.root⟩
  obtain ⟨-, hcl⟩ := SLCase.clean_spec laws hUs hps'
  have hS : ∀ m₁ m₂, (k.next Kt).strip.value Kt m₁ m₂ = 0 := by
    obtain ⟨w, L, -, -, -, -, -, -, -, -, -, -, hcase⟩ := h.W_listing laws hcp hf
    rcases hcase with ⟨-, R, restW, hWi⟩ | ⟨-, hWo⟩
    · obtain ⟨dat, hws, -, -⟩ := h.inner_case laws hcp hf hWi
      have hnd := dat.blKc_nodup inv fresh
      have hw : (k.next Kt).strip.whites =
          ⟨pullList (k.move₁.cut k.S₀.C).flag (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L),
            k.S₀.blMap k.pl Kt k.s R (k.S₀.blP k.pl k.s w L).length⟩ ::
          restW.map fun w' => ⟨pullList (k.move₁.cut k.S₀.C).flag w'.ds, w'.R⟩ := by
        unfold SLCase.next
        rw [hws]
        exact SLCase.inner_whites_sl k.S₀ k.pl k.s k.move₁
      intro m₁ m₂
      refine Frame.value_zero_of Kt _ (fun κ ℓ => ?_) m₁ m₂
      unfold Frame.integrand Frame.regionProd
      show _ * _ * ((k.next Kt).strip.whites.map _).prod * _ = 0
      rw [hw, List.map_cons, List.prod_cons]
      dsimp only
      rw [OState.blMap_zero_of k.S₀ k.pl k.s Kt hnd hZ]
      simp
    · obtain ⟨dat, hws, hps, hom⟩ := h.outer_case laws hcp hf hWo
      have hnd := dat.blKc_nodup inv fresh
      have hp₀ : k.S₀.pieces = [.face (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L)] := by
        obtain ⟨X, hX⟩ : ∃ X, k.S₀.pieces = [.face X] := by
          rw [SLCase.Valid.S₀_eq h.valid, blNorm_pieces_lift, h.pieces, pieces_rotateBy_face]
          exact ⟨_, rfl⟩
        rw [hX] at hWo ⊢
        rw [List.mem_singleton, Piece.face.injEq] at hWo
        rw [hWo]
      have e₀ : k.next Kt = SLCase.next Kt ⟨k.S₀, k.pl, k.s, k.move₁, k.S₀.whites, k.S₀.pieces,
          k.S₀.blOM k.pl Kt k.s (k.move₁.cut k.S₀.C) k.S₀.whites⟩ := by
        show k.S₀.blNext k.pl Kt k.s (k.move₁.cut k.S₀.C) k.ws k.ps k.om = _
        rw [hws, hps, hom]
        rfl
      intro m₁ m₂
      refine Frame.value_zero_of Kt _ (fun κ ℓ => ?_) m₁ m₂
      obtain ⟨A, B, -, -, -, hvalO⟩ := SLCase.outer_value_sl inv dat k.move₁ fresh hWo hp₀ κ ℓ
      unfold Frame.integrand
      rw [e₀, hvalO, OState.blMap_zero_of k.S₀ k.pl k.s Kt hnd hZ]
      simp
  rw [hvalF m₁ m₂, show SLCase.final Kt k = (((k.next Kt).strip.dropGhosts Kt).wrapRoot.dropGhosts Kt) from rfl,
    hcl m₁ m₂, hS m₁ m₂, mul_zero]

/-- **The state of the final digon vanishes when its map of `W` does**: the value of the state is `0` when the closed
tree of the leaf vanishes on the state. -/
theorem value_zero_final (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true)
    (hZ : ∀ ℓ : ℕ → ℕ, Valid Kt.dim ((k.S₀.blK k.pl k.s).map k.S₀.ltr) ((k.S₀.blK k.pl k.s).map ℓ) →
      Valid Kt.dim ((k.pl.blD₁ k.s ++ k.pl.blD₂ k.s).map k.S₀.ltr) ((k.pl.blD₁ k.s ++ k.pl.blD₂ k.s).map ℓ) →
      ∑ c : Fin (Kt.strand k.s).q, (k.pl.blT k.s).val (Kt.strand k.s) c.val (fun _ => 0) ℓ *
        (k.S₀.blG k.pl Kt k.s).val (Kt.strand k.s) c.val (fun _ => 0) ℓ = 0)
    (m₁ m₂ : ℕ) : st.value Kt m₁ m₂ = 0 := by
  have hp := h.pieces
  have spot := h.spot
  have hu := h.uinv
  have hb := h.black
  have hmv := h.move
  have hcd := h.away
  obtain ⟨pl, move₁, dat, fresh, rfl⟩ := h.lyd_case hfin hside
  have inv : StateInv Kt letters decs PM ((st.liftAt c).blNorm y true) :=
    SLCase.Valid.stateInv hu hp spot hb hmv hcd h.valid
  have hnd := dat.toBL.blKc_nodup inv fresh
  obtain ⟨-, -, -, -, hV⟩ := lyd_unmarked hu hp spot laws hcp hb hmv hcd dat fresh move₁
  have hone : ∃ ds₀, ((st.liftAt c).blNorm y true).pieces = [.face ds₀] := by
    rw [blNorm_pieces_lift, hp, pieces_rotateBy_face]
    exact ⟨_, rfl⟩
  have hN : ∀ a b : ℕ, (((st.liftAt c).blNorm y true).lydNext Kt move₁).value Kt a b = 0 := by
    intro a b
    refine Frame.value_zero_of Kt _ (fun κ ℓ => ?_) a b
    obtain ⟨A, B, -, -, -, hO⟩ := SLCase.digon_value_sl inv dat move₁ fresh hone ℓ
    unfold Frame.integrand Frame.outerVal
    have hO' : (((st.liftAt c).blNorm y true).lydNext Kt move₁).frame.outerMap
        ((itemLegs (((st.liftAt c).blNorm y true).lydNext Kt move₁).frame.outerReading).map ℓ) = 0 := by
      refine hO.trans ?_
      exact OState.blMap_zero_of _ pl true Kt hnd hZ _ _ _
    rw [hO']
    simp
  rw [hV m₁ m₂, OState.value_stripEnd]
  simp [hN]

end SlAt

end SymPlGH.Paper.Section14Record
