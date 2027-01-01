module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacFormsDisk
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacFormsHold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormInv
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentForms
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvJuxtTyped
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvChain
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvShapes

/-!
# The stored form of the face beyond the stem after the vacuum step (Theorem 14.10, `The content`; Lemma 14.23)

The face beyond the stem of the deleted `Q` reads its old content with `β_N` at the far side of the crossing: the
content is rotated by the letters of the items `Y₁`, juxtaposed with `β_N`, and rotated back by the letters of `Y₂`
(`vacBeyondStep`). Each step keeps the invariant of the form (`FormStepI`, `FormStepJ`): a rotation, through the
rotation maps of the record (`FormStepI.vacRot`); the juxtaposition with `β_N`, whose form has the gathering of `N`
alone as its map and `β_N` as its node (its runs by `formRunsX_holdBase`, its codes legs of the gathering), through
the gathering map of the kit (`FormStepJ.vacJuxt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace FormStepI

/-- **A rotation by the letters of a list of items** keeps the invariant of the form, through the rotation maps of
`R`. -/
theorem vacRot {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (Y : List RItem) {rf : Record × BVForm}
    (hb : FormBelow rf) : FormStepI Cat K rf (vacRotStep ops r₀ Y rf) ∧ FormBelow (vacRotStep ops r₀ Y rf) := by
  by_cases hY : Y = []
  · have e : vacRotStep ops r₀ Y rf = rf := by unfold vacRotStep; rw [if_pos hY]
    rw [e]; exact ⟨refl rf, hb⟩
  set ch := dualChain r₀ rf.1.program.length Y with hch
  set r₁ := rf.1.vacPushWords ch.1 with hr₁
  have e : vacRotStep ops r₀ Y rf =
      (r₁.pushExprs (rotateNodes ops r₁ rf.2 ch.2 (itemsLetters' r₀ Y)), rotateForm ops r₁ rf.2 ch.2) :=
    vacRotStep_eq ops r₀ hY rf
  have hlen : (r₁.pushExprs (rotateNodes ops r₁ rf.2 ch.2 (itemsLetters' r₀ Y))).exprs.length =
      r₁.exprs.length + 5 := by
    rw [Record.pushExprs_length]; rfl
  have hext : rf.1.Extends (vacRotStep ops r₀ Y rf).1 := vacExt_rotStep ops r₀ Y rf
  have hb' : rf.2.map < r₁.exprs.length ∧ rf.2.node < r₁.exprs.length := hb
  refine ⟨⟨hext, fun R hR hE hsh => ?_⟩, ?_⟩
  · rw [e] at hR hsh ⊢
    have hx : ∀ i (en : ENode), (rotateNodes ops r₁ rf.2 ch.2 (itemsLetters' r₀ Y))[i]? = some en →
        R.exprs[r₁.exprs.length + i]? = some en := fun i en hi => hR.getElem?_mg (pushExprs_getElem? r₁ _ i en hi)
    have hsh' : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (r₁.exprs.length + 4)) := hsh
    have h4 : R.exprs[r₁.exprs.length + 4]? = some (.rotate rf.2.node (itemsLetters' r₀ Y)) := hx 4 _ rfl
    refine ⟨Record.noShOcc_of_rotate hE.toExpOK h4 (by omega) hsh', fun lo hi H => ?_⟩
    obtain ⟨X, hT, hnd, hcd⟩ := H
    obtain ⟨X', hc, hT', -⟩ := Record.formAtX_rotNodes ops hE.toExpOK hE.rot hx hb'.1 hb'.2 X hT hsh'
    refine ⟨X', hT', ?_, ?_⟩
    · show (codesAt (Record.nodeTagged Cat K R (r₁.exprs.length + 3)) 0).Nodup; rw [hc]; exact hnd
    · show ∀ x ∈ codesAt (Record.nodeTagged Cat K R (r₁.exprs.length + 3)) 0, _; rw [hc]; exact hcd
  · rw [e]
    show r₁.exprs.length + 3 < _ ∧ r₁.exprs.length + 4 < _
    rw [hlen]; omega

end FormStepI

/-! ## The form of `β_N` -/

/-- **The form of a base vector keeps the runs of its map against its node**: the base vector of `N` at `n` and the
gathering of `N` alone at `n + 1`; the codes of the map are legs of the gathering. -/
theorem formInvAt_vacBeta {R : Record} (hE : Record.ExpOKP Cat K R) {n tb th pA : ℕ}
    (eβ : R.exprs[n]? = some (.fixed tb [] [pA])) (eh : R.exprs[n + 1]? = some (.fixedMap th [pA] [pA])) :
    Record.FormAtX Cat K R (n + 1) n ∧ Record.TgtNodesAt K R n ∧
      LegCodesIn (n + 1) 0 1 (Record.nodeTagged Cat K R (n + 1)) := by
  set v := Cat.flatW (legWord R.program [pA]) with hv
  have hlβ := vacFixed_legs (K := K) eβ
  have hlh : R.exprLegs K (n + 1) = some ([Item.node pA false], [Item.node pA false]) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp eh
    rw [exprLegs_eq K R (n + 1) hj, hej]; rfl
  obtain ⟨kh, hkh⟩ := vacFixedMap_some hE.cov eh
  obtain ⟨kβ, hkβ, xβ⟩ := plusAt_fixed_shape eβ (hE.plusAt hlβ)
  have xh : Record.nodeTagged Cat K R (n + 1) = Cat.wrapOcc R.program (Cat.legTag R.program (n + 1) 0) kh v v :=
    nodeTagged_eq_of_plusAt (plusAt_fixedMap eh hkh)
  have xβ' : Record.nodeTagged Cat K R n = Cat.wrapOcc R.program (Cat.legTag R.program n 0) kβ [] v := by
    rw [nodeTagged_eq_of_plusAt (hE.plusAt hlβ), xβ]; rfl
  have hwA := Cat.fixed_words _ _ _ _ hkh
  have hwB := Cat.fixed_words _ _ _ _ hkβ
  have hlu : (P.R.signature.input kh).length = v.length := by rw [hwA.1]; simp [v, PlusCatalogue.flatW]
  have hlv : (P.R.signature.output kh).length = v.length := by rw [hwA.2]; simp [v, PlusCatalogue.flatW]
  have hin : (P.R.signature.input kβ).length = 0 := by rw [hwB.1]; simp [legWord]
  have hout : (P.R.signature.output kβ).length = v.length := by rw [hwB.2]; simp [v, PlusCatalogue.flatW]
  have gβ : R.exprs.getD n (.cup 0) = .fixed tb [] [pA] := by
    rw [List.getD_eq_getElem?_getD, eβ]; rfl
  have gh : R.exprs.getD (n + 1) (.cup 0) = .fixedMap th [pA] [pA] := by
    rw [List.getD_eq_getElem?_getD, eh]; rfl
  have hkβ' : (Cat.fixed tb (legWord R.program []) (legWord R.program [pA])).isSome = true := by rw [hkβ]; rfl
  have hkh' : (Cat.fixed th (legWord R.program [pA]) (legWord R.program [pA])).isSome = true := by rw [hkh]; rfl
  have wβ : Record.legWords Cat K R n 0 = some ([], v) := by
    unfold Record.legWords; rw [gβ]; dsimp only; rw [if_pos ⟨rfl, hkβ'⟩]; simp [v, legWord, PlusCatalogue.flatW]
  have wh : Record.legWords Cat K R (n + 1) 0 = some (v, v) := by
    unfold Record.legWords; rw [gh]; dsimp only; rw [if_pos ⟨rfl, hkh'⟩]
  have hml : ∀ t < v.length, Record.legLeaf Cat R n 0 t = Record.legLeaf Cat R (n + 1) 0 (v.length + t) := by
    intro t _
    unfold Record.legLeaf; rw [gβ, gh]
    simp [v, legWord, PlusCatalogue.flatW]
  have hlet : ∀ t < v.length, Record.legLetter Cat K R n 0 t = Record.legLetter Cat K R (n + 1) 0 (v.length + t) := by
    intro t _
    unfold Record.legLetter; rw [wβ, wh]
    simp only [Option.bind_some, List.nil_append]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hma : ∀ t < v.length, Record.legAux Cat K R n 0 t = Record.legAux Cat K R (n + 1) 0 (v.length + t) := by
    intro t ht
    unfold Record.legAux; rw [hlet t ht]
  have hrs : ∀ t < v.length, Record.runStarts Cat K R n 0 t = Record.runStarts Cat K R (n + 1) 0 (v.length + t) := by
    intro t ht
    unfold Record.runStarts; rw [hma t ht]
    congr 1
    unfold Record.legLeaving; rw [wβ, wh]
    simp only [List.length_nil, Nat.not_lt_zero, if_false, List.nil_append, Nat.not_lt.mpr (Nat.le_add_right _ _),
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  obtain ⟨back, fwd, bB, bF, NM, NC, X⟩ := formRunsX_holdBase (Cat := Cat) (K := K) (r := R) (i := n + 1) (i' := n)
    (kA := kh) (kB := kβ) (u := v) (v := v) (gatherShape_fixed R.program (n + 1) th [pA] [pA] hkh) hlu hlv hin hout
    (PlusCatalogue.flatW_listed _) (PlusCatalogue.flatW_listed _) hml hrs hma hE.pos
  refine ⟨⟨⟨_, _, hlh, hlβ⟩, back, fwd, bB, bF, NM, NC, by rw [xh, xβ']; exact X⟩, ?_, ?_⟩
  · refine tgtNodesAt_of hE.typed hlβ ?_
    intro it hit; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hit; exact ⟨pA, false, hit⟩
  · rw [xh]; exact legCodesIn_wrapOcc R.program (n + 1) 0 kh v v

/-! ## The juxtaposition with `β_N` -/

/-- **The juxtaposition with `β_N` keeps the invariant of the form**: the codes of the content name nodes before the
base vector, those of the form of `β_N` the gathering of `N` alone, and those of the gathering map its node. -/
theorem FormStepJ.vacJuxt (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hcolW : ∀ ws : List ℕ, (∀ b ∈ ws, ∃ s, K.bank s (K.wire b)) →
      ∀ a ∈ Cat.flatW (ws.map K.wire), Cat.isColour a = false)
    {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (N pA : ℕ) {rf : Record × BVForm} (hb : FormBelow rf)
    (hbank : ∀ b ∈ slOptWires rf.2.right rf.2.left ++ [N], ∃ s, K.bank s (K.wire b))
    (hpA : pA < rf.1.program.length) (hpw : rf.1.program.word pA = [K.wire N]) :
    FormStepJ Cat K rf (vacJuxtStep ops N pA rf) ∧ FormBelow (vacJuxtStep ops N pA rf) := by
  obtain ⟨hm₁, hn₁⟩ := hb
  set f₁ := rf.2 with hf₁
  set n := rf.1.exprs.length with hn
  set fβ : BVForm := ⟨n, none, some N, n + 1⟩ with hfβ
  set gR := ops.gatherR f₁.right f₁.left none (some N) with hgR
  set gL := ops.gatherL f₁.right f₁.left none (some N) with hgL
  set tag := ops.gatherTag f₁.right f₁.left none (some N) with htag
  set ci := ops.gatherConst f₁.right f₁.left none (some N) with hci
  set r₀ := rf.1.pushExprs [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA]] with hr₀
  set r₁ := r₀.vacPushWords (wireNodes K [gR, gL, f₁.right, f₁.left]) with hr₁
  set b := rf.1.program.length with hb'
  set src := wireAddrs b [gR, gL] with hsrc
  set tgt := wireAddrs (b + src.length) [f₁.right, f₁.left] ++ [pA] with htgt
  set r₂ := r₁.pushExpr (.fixedMap tag src tgt) with hr₂
  have l₀ : r₀.exprs.length = n + 2 := by rw [hr₀, Record.pushExprs_length]; rfl
  have l₁ : r₁.exprs.length = n + 2 := l₀
  have l₂ : r₂.exprs.length = n + 3 := by simp [hr₂, Record.pushExpr, l₁]
  have pl₀ : r₀.program = rf.1.program := Record.pushExprs_program rf.1 _
  set L := juxtNodes (n + 3) f₁ fβ (n + 2) ci with hL
  have e : vacJuxtStep ops N pA rf = (r₂.pushExprs L, ⟨n + 6, gR, gL, n + 5⟩) := by
    show (r₂.pushExprs (juxtNodes r₂.exprs.length f₁ fβ (n + 2) ci),
      (⟨r₂.exprs.length + 3, gR, gL, r₂.exprs.length + 2⟩ : BVForm)) = _
    rw [l₂]
  have hlen : (r₂.pushExprs L).exprs.length = n + 7 := by rw [Record.pushExprs_length, l₂]; rfl
  have hext : rf.1.Extends (vacJuxtStep ops N pA rf).1 := vacExt_juxtStep ops N pA rf
  rw [e] at hext ⊢
  refine ⟨⟨hext, fun R hR hE hsh => ?_⟩, by show n + 5 < _ ∧ n + 6 < _; rw [hlen]; omega⟩
  -- the nodes in `R`
  have hR₁ : r₁.Extends R := slExt_trans (vacExt_pushExpr r₁ _) (slExt_trans (pushExprs_extends r₂ L) hR)
  have hR₀ : r₀.Extends R := slExt_trans (vacPushWords_extends r₀ _) hR₁
  have g₀ : ∀ i (en : ENode), ([.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA]] :
      List ENode)[i]? = some en → R.exprs[n + i]? = some en := fun i en hi =>
    hR₀.getElem?_mg (pushExprs_getElem? rf.1 _ i en hi)
  have gt : ∀ i (en : ENode), L[i]? = some en → R.exprs[n + 3 + i]? = some en := fun i en hi => by
    have := hR.getElem?_mg (pushExprs_getElem? r₂ L i en hi); rwa [l₂] at this
  have eβ : R.exprs[n]? = some (.fixed (ops.baseTag N) [] [pA]) := g₀ 0 _ rfl
  have eh : R.exprs[n + 1]? = some (.fixedMap (ops.holdTag false N) [pA] [pA]) := g₀ 1 _ rfl
  have e0 : R.exprs[n + 2]? = some (.fixedMap tag src tgt) := by
    have h₂ : r₂.exprs[r₁.exprs.length]? = some (.fixedMap tag src tgt) := by
      simp [hr₂, Record.pushExpr]
    have := (slExt_trans (pushExprs_extends r₂ L) hR).getElem?_mg h₂
    rwa [l₁] at this
  have e1 : R.exprs[n + 2 + 1]? = some (.mtensor f₁.map fβ.map) := gt 0 _ rfl
  have e2 : R.exprs[n + 2 + 2]? = some (.mcomp (n + 2) (n + 2 + 1)) := gt 1 _ rfl
  have e3 : R.exprs[n + 2 + 3]? = some (.scalar ci (n + 2 + 2)) := gt 2 _ rfl
  have e4 : R.exprs[n + 2 + 4]? = some (.juxt f₁.node fβ.node) := gt 3 _ rfl
  have hsh' : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (n + 2 + 4)) := hsh
  obtain ⟨hsh₁, -⟩ := Record.noShOcc_of_juxt hE.toExpOK e4 (by omega) (by show n < _; omega) hsh'
  refine ⟨hsh₁, fun lo hlo H₁ => ?_⟩
  -- the form of `β_N`
  obtain ⟨X₂, hT₂, hcβ⟩ := formInvAt_vacBeta hE.toExpOKP eβ eh
  -- the gathering map
  have hcov := hE.cov _ (List.mem_of_getElem? e0)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hcov
  have hwB : legWord R.program tgt = (slOptWires f₁.right f₁.left ++ [N]).map K.wire := by
    obtain ⟨more, hmore⟩ := hR₁.program
    have hp : R.program = (rf.1.program ++ wireNodes K [gR, gL]) ++ wireNodes K [f₁.right, f₁.left] ++ more := by
      rw [hmore, show r₁.program = r₀.program ++ wireNodes K [gR, gL, f₁.right, f₁.left] from rfl, pl₀]
      have : wireNodes K [gR, gL, f₁.right, f₁.left] = wireNodes K [gR, gL] ++ wireNodes K [f₁.right, f₁.left] :=
        wireNodes_append K [gR, gL] [f₁.right, f₁.left]
      rw [this]; simp only [List.append_assoc]
    obtain ⟨more', hmore'⟩ := hR₀.program
    have hl : (rf.1.program ++ wireNodes K [gR, gL]).length = b + src.length := by
      rw [List.length_append, length_wireNodes, hsrc, length_wireAddrs]
    have h1 : legWord R.program (wireAddrs (b + src.length) [f₁.right, f₁.left]) =
        ([f₁.right, f₁.left].flatMap Option.toList).map K.wire := by
      rw [hp, ← hl]; exact legWord_wireAddrs K [f₁.right, f₁.left] _ more
    have h2 : legWord R.program [pA] = [K.wire N] := by
      rw [hmore', pl₀]; simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [WordProgram.word_append _ _ hpA, hpw]
    rw [htgt, legWord, List.flatMap_append, ← legWord, ← legWord, h1, h2]
    simp [slOptWires]
  have hcol : ∀ a ∈ Cat.flatW (legWord R.program tgt), Cat.isColour a = false := by
    rw [hwB]; exact hcolW _ hbank
  obtain ⟨X₁, hT₁, hnd₁, hcd₁⟩ := H₁
  have Y := Record.formRunsX_gather_at hinj htr hE.toExpOK hE.pos e0 e1 e2 (by omega) (by show n + 1 < _; omega) hk
    hcol X₁ X₂
  obtain ⟨X', hc, hT'⟩ := Record.formAtX_juxtNodes hE.toExpOK e0 e1 e2 e3 e4 (by omega) (by show n + 1 < _; omega)
    (by omega) (by show n < _; omega) hk Y X₁ X₂ hT₁ hT₂
  have hG := legCodesIn_wrapOcc (Cat := Cat) R.program (n + 2) 0 k (Cat.flatW (legWord R.program src))
    (Cat.flatW (legWord R.program tgt))
  refine ⟨X', hT', ?_, ?_⟩
  · show (codesAt (Record.nodeTagged Cat K R (n + 2 + 3)) 0).Nodup
    rw [hc]
    refine List.nodup_append.mpr ⟨hG.1, List.nodup_append.mpr ⟨hnd₁, hcβ.1, fun x hx y hy hxy => ?_⟩,
      fun x hx y hy hxy => ?_⟩
    · subst hxy
      obtain ⟨a1, a2⟩ := hcd₁ x hx
      obtain ⟨jj, o, -, -, rfl⟩ := hcβ.2 x hy
      rw [legOfCode_legCode] at a2
      simp only at a2
      omega
    · obtain ⟨jj, o, -, -, rfl⟩ := hG.2 x hx
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨a1, a2⟩ := hcd₁ y hy
        rw [← hxy, legOfCode_legCode] at a2
        simp only at a2
        omega
      · obtain ⟨jj', o', -, -, h⟩ := hcβ.2 y hy
        rw [← hxy] at h
        have := congrArg (fun m => (legOfCode m).1) h
        simp only [legOfCode_legCode] at this
        omega
  · show ∀ x ∈ codesAt (Record.nodeTagged Cat K R (n + 2 + 3)) 0, _
    rw [hc]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨jj, o, -, -, rfl⟩ := hG.2 x hx
      rw [legOfCode_legCode]
      exact ⟨by omega, by rw [hlen]; omega⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨a1, a2⟩ := hcd₁ x hx; exact ⟨a1, by rw [hlen]; omega⟩
      · obtain ⟨jj, o, -, -, rfl⟩ := hcβ.2 x hx
        rw [legOfCode_legCode]
        exact ⟨by omega, by rw [hlen]; omega⟩

end SymPlGH.Paper.Section14Record
