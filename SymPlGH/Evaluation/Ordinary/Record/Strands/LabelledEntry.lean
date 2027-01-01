module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledIdentity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessValues
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ClosedStrandData

/-!
# The entry of the labelled template

See Section 17. The strand evaluation program on a closed template of labelled atoms, read at two tuples
of tags, computes the template value when every atom is in ribbon form at every labelled configuration and the moves
of the programs are homogeneous (`strandValue_templateL`): the moves are then in range from the width `0` and end at
the width `0` (`PExpr.flatten_spec`), and homogeneity passes to the entries of the template (`homogAllL_template`).

For the compiled expression this is the labelled template of the compiled layers (`strandValue_compiledTemplateSL`):
the keyed programs over the labelled letters are homogeneous when the frames and the fixed letters of the slots are,
at every label (`progsLc_homog`). Where the law passes, a keyed move is the move of the closed strand data at the label
of its face (`localMoveL_keyE_pass_eq`); where it fails, its letter is the zero letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement Strand LabelProp

/-! ## The strand value of a closed template of labelled atoms -/

section Generic

variable {n : ℕ} (s : Fin n → ℕ) {S : CouponSignature n} {m R D nC : ℕ} [NeZero D]
  (couponL : Fin S.coupons → List (LocalEntry m R))
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K) (tabL : Fin R → Fin S.coupons → ConfigL D nC → Fin m × ZMod 2)

/-- Every entry of a template of labelled atoms is homogeneous at every pair of tuples. -/
def HomogAllL (P : List (RefEntryL m R S.coupons nC)) : Prop :=
  ∀ e ∈ P, ∀ z : List (Fin D) × List (Fin D), MoveHomog par (codeMove Tab (instantiateRefL tabL z e))

/-- The move code of an instantiated shifted labelled entry. -/
theorem codeMove_instL_shiftRefL (z : List (Fin D) × List (Fin D)) (k : ℕ) (e : RefEntryL m R S.coupons nC) :
    codeMove Tab (instantiateRefL tabL z (shiftRefL k e)) =
      (shiftMove k (codeMove Tab (instantiateRefL tabL z e)).1, (codeMove Tab (instantiateRefL tabL z e)).2) := by
  obtain ⟨⟨kind, i, a, sh⟩, b, at', κ⟩ := e
  fin_cases kind <;> cases b <;> rfl

/-- **The template of an expression over homogeneous programs is homogeneous.** -/
theorem homogAllL_template (hH : ∀ c, ∀ e ∈ couponL c, ∀ τ, MoveHomog par (localMoveL Tab tabL c τ e)) :
    ∀ {u v : List (Fin n)} (E : RefExprL S nC u v), HomogAllL L par Tab tabL (RefExprL.template s couponL E)
  | _, _, .atom a => by
    intro e he z
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rw [instantiateRefL_place]
    exact hH a.1 e' he' _
  | _, _, .id _ => by
    intro e he
    simp [RefExprL.template] at he
  | _, _, .comp f g => by
    intro e he z
    rcases List.mem_append.mp he with h | h
    · exact homogAllL_template hH f e h z
    · exact homogAllL_template hH g e h z
  | _, _, .tensor f g => by
    intro e he z
    rcases List.mem_append.mp he with h | h
    · exact homogAllL_template hH f e h z
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h
      rw [codeMove_instL_shiftRefL]
      exact (moveHomog_shiftMove L par _ _).mpr (homogAllL_template hH g e' he' z)

/-- **The strand evaluation program computes the value of a closed template of labelled atoms** when the atoms are in
ribbon form at every labelled configuration and the programs are homogeneous. -/
theorem strandValue_templateL
    (matAtL : ConfigL D nC → ∀ c, Matrix (WordIdx (strandDim (d := sd) s) (S.output c))
      (WordIdx (strandDim (d := sd) s) (S.input c)) L.K)
    (hR : RibbonFormAtL Tab s couponL tabL par matAtL)
    (hH : ∀ c, ∀ e ∈ couponL c, ∀ τ, MoveHomog par (localMoveL Tab tabL c τ e))
    (z : List (Fin D) × List (Fin D)) (E : RefExprL S nC [] []) :
    (strandValueProgram L par Tab).run ((RefExprL.template s couponL E).map (instantiateRefL tabL z)) =
      refTemplateValueL Tab tabL par z (RefExprL.template s couponL E) := by
  have e : ((((RefExprL.template s couponL E).map (instantiateRefL tabL z)).map MoveCode.decode).map
      fun μ => μ.1.toMove Tab) = (RefExprL.template s couponL E).map (refMoveL Tab tabL z) := by
    simp only [List.map_map]; rfl
  have hf := template_map_refMoveL Tab s couponL tabL z E
  obtain ⟨h1, h2, -⟩ := PExpr.flatten_spec par (atomFormL_of_ribbonFormAtL Tab s couponL tabL par matAtL hR z) E
  have hH' := homogAllL_template s couponL L par Tab tabL hH E
  rw [strandValue_of_valid L par Tab _ (by rw [e, hf]; exact h1) (by rw [e, hf]; exact h2) (fun μ hμ => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hμ
    exact hH' e' he' z), e]
  rfl

end Generic

/-! ## Homogeneity of the programs read at their tags -/

section Plain

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {D : ℕ} [NeZero D]

/-- **Every entry of the program of a role read at its tags is a slot entry or a crossing**, so a property of these
entries holds on the whole program. -/
theorem roleProgT_forall {W' : Type} (letterOf : CompiledLetter N → Fin T.letters) (words : W' → List (LineLetter N))
    (blockC : W' → Fin T.signature.coupons)
    (P : LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) D)
      (slotCount N T.letters T.signature.coupons) → Prop)
    (hs : ∀ kind pos (sl : Slot N T.letters T.signature.coupons), P (slotE kind pos sl)) (hc : ∀ pos, P (crossE pos))
    (k : CompiledRole N W') : ∀ x ∈ roleProgT (D := D) letterOf words blockC k, P x.1 := by
  have hR := roleProg_forall (D := D) words blockC P hs hc
  have hcups : ∀ (pre : FaceSteps N) (ws : List (LineLetter N)),
      ∀ x ∈ lineCupsT (L := T.letters) (C := T.signature.coupons) (D := D) pre ws, P x.1 := by
    intro pre ws x hx
    have : x.1 ∈ (lineCupsT (L := T.letters) (C := T.signature.coupons) (D := D) pre ws).map Prod.fst :=
      List.mem_map_of_mem hx
    rw [lineCupsT_fst] at this
    obtain ⟨b, -, hb⟩ := List.mem_map.1 this
    rw [← hb]; exact hs _ _ _
  intro x hx
  cases k with
  | swap ℓ ℓ' =>
    simp only [roleProgT, List.mem_append, List.mem_map] at hx
    rcases hx with (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · simp only [strandReaders, List.mem_map] at hy; obtain ⟨j, -, rfl⟩ := hy; exact hs _ _ _
    · simp only [strandReaders, List.mem_map] at hy; obtain ⟨j, -, rfl⟩ := hy; exact hs _ _ _
    · exact hR _ _ hy
    · simp only [lineMarks, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact hs _ _ _
    · simp only [lineMarks, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact hs _ _ _
  | block w =>
    simp only [roleProgT, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hy
    · simp only [gradeReaders, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with ⟨j, -, rfl⟩ | rfl | rfl <;> exact hs _ _ _
    · exact hcups _ _ x hy
  | root | copy | counit | split _ | cup _ | edge _ | cap _ | evenField _ | oddField _ _ | oddLeaf _ _
  | exch _ _ =>
    simp only [roleProgT, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hR _ _ hy

variable {G : Type} [CommGroup G] [DecidableEq G] (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) {n sd : ℕ} [NeZero sd]
  (crd : G × Fin n ↪ Fin sd) (trs : SlotKey N → Config D → G × G × G)
  (fr : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin D → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σ : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfr : ∀ sl v v₁ v₂, HomogMat parI (fr sl v v₁ v₂) (frSh sl (v, v₁, v₂)))
  (hfrR : ∀ sl (τ : Config D) h, HomogMat parI (frR sl τ.1 h) (frSh sl τ))
  (hplainH : ∀ (sl : Slot N T.letters T.signature.coupons) (τ : Config D), sl.Plain → HomogMat par (plainM sl) (frSh sl
      τ))

include hpar hfr hfrR hplainH in
/-- **The programs of the coupons read at their tags are homogeneous** at every configuration. -/
theorem couponLSP_homog (c : Fin T.signature.coupons) :
    ∀ e ∈ couponLSP ρ roleOf (d := D) c, ∀ τ, MoveHomog par (localMove (strandTab crd trs fr frR frSh plainM)
      (strandTabOf crd trs fr frR frSh plainM) τ e) := by
  intro e he
  simp only [couponLSP, couponLSPT, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact roleProgT_forall ρ.letter ρ.words (fun w => ρ.coupon (.block w))
    (fun e => ∀ τ, MoveHomog par (localMove (strandTab crd trs fr frR frSh plainM)
      (strandTabOf crd trs fr frR frSh plainM) τ e))
    (fun kind pos sl τ =>
      homog_slotE crd trs fr frR frSh plainM par parI hpar hfr hfrR hplainH kind pos sl τ)
    (fun pos τ => homog_crossE crd trs fr frR frSh plainM par pos τ) (roleOf c) x hx

include hpar hfr hfrR hplainH in
/-- **The programs of the coupons read at their tags, over the closed tables, are homogeneous.** -/
theorem couponLCP_homog (c : Fin T.signature.coupons) :
    ∀ e ∈ couponLCP ρ roleOf (d := D) c, ∀ τ, MoveHomog par
      (localMove (strandTabC crd trs fr frR frSh plainM σ)
        (strandTabOfC crd trs fr frR frSh plainM σ) τ e) :=
  homog_mapEntry closeLetter (closedKind false false) _ _ _ _
    (strandTabC_close crd trs fr frR frSh plainM σ)
    (strandTabOfC_close crd trs fr frR frSh plainM σ) par _
    (couponLSP_homog ρ roleOf crd trs fr frR frSh plainM par parI hpar hfr hfrR hplainH c)

end Plain

/-! ## Homogeneity of the keyed programs over the labelled letters -/

section Cells

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **Where the law passes, a keyed move with its parity shift is that of the closed strand data at the label of the
face where the entry is drawn.** -/
theorem localMoveL_keyE_pass_eq (c : Fin (withReaders T.signature).coupons) (τL : ConfigL d (1 + 2 * N))
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) c τL.1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1)
      (τL.2.2.getD 0 labDflt) (τL.2.2.getD 1 labDflt) = true)
    (i : ℕ) (hi : i < posBound ρ roleOf (d := d))
    (e : LocalEntry (closedSlotLetters N T d) (closedSlots N T)) (he : CrossPlain e) :
    localMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c τL
        (keyE ρ roleOf i (mapEntry toLetterL id e)) =
      localMove (strandTabC crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c
                i))) (frAt frL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c
                i))) (frRAt frRL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i))) (frShAt frSh
                (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i)))
          (plainAt plainML (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i))) σc)
        (strandTabOfC crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c
                i))) (frAt frL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c
                i))) (frRAt frRL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i))) (frShAt frSh
                (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i)))
          (plainAt plainML (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i))) σc) τL.1 e := by
  obtain ⟨⟨k, p, a, z⟩, b, κ⟩ := e
  cases b
  · obtain rfl : k = 0 := he rfl
    simp [localMoveL, instLocalL, localMove, instLocal, codeMove, MoveCode.decode, mapEntry, keyE, SMove.toMove]
  · have hdec := keyE_decode ρ roleOf i (mapEntry (toLetterL (N := N) (T := T) (d := d) (nJ := nJ)) id
          ((k, p, a, z), (true, κ))) hi
    simp only [mapEntry, id] at hdec
    have hcell : tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc
          (keyE ρ roleOf i (mapEntry (toLetterL (N := N) (T := T) (d := d) (nJ := nJ)) id
          ((k, p, a, z), (true, κ)))).2.2 c τL =
        tabOfL (c := 2) (tabLLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) κ τL.1
          (eJ (faceLabel tagTr lineR τL.1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1)
            (faceOf ρ roleOf (d := d) c i))) := by
      simp only [tabLabc, tabLab, cellLc, hchk, ↓reduceIte, mapEntry, id, hdec]
    have hletter : ∀ L' : J₀, TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc
        (tabOfL (c := 2) (tabLLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) κ τL.1 (eJ L')).1 =
        strandTabC crd (xTrs tagTr lineR trXL L') (frAt frL L') (frRAt frRL L') (frShAt frSh L') (plainAt plainML L') σc
          (strandTabOfC crd (xTrs tagTr lineR trXL L') (frAt frL L') (frRAt frRL L') (frShAt frSh L') (plainAt plainML
              L') σc κ
            τL.1).1 := by
      intro L'
      rw [TabLc, TabOfL_tabOfL]
      simp [tabLLc, strandTabC, strandTabOfC, closedLetters, TabOf_tabOf]
    have hsh : ∀ L' : J₀, (tabOfL (c := 2) (tabLLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) κ τL.1 (eJ L')).2 =
        (strandTabOfC crd (xTrs tagTr lineR trXL L') (frAt frL L') (frRAt frRL L') (frShAt frSh L') (plainAt plainML
            L') σc κ
          τL.1).2 := by
      intro L'
      simp [tabOfL, tabLLc, strandTabOfC, tabOf]
    simp only [localMoveL, instLocalL, localMove, instLocal, mapEntry, id, ↓reduceIte, codeMove, MoveCode.decode, keyE]
    simp only [keyE, mapEntry, id] at hcell
    rw [hcell]
    split_ifs <;> simp [SMove.toMove, hletter, hsh]

/-- **A keyed move is homogeneous** when the moves of the closed strand data of its entry are, at every label. -/
theorem localMoveL_keyE_homog (c : Fin (withReaders T.signature).coupons) (τL : ConfigL d (1 + 2 * N)) (i : ℕ)
    (hi : i < posBound ρ roleOf (d := d)) (e : LocalEntry (closedSlotLetters N T d) (closedSlots N T))
    (he : CrossPlain e)
    (hH : ∀ L' : J₀, MoveHomog par (localMove (strandTabC crd (xTrs tagTr lineR trXL L') (frAt frL L') (frRAt frRL L')
      (frShAt frSh L') (plainAt plainML L') σc) (strandTabOfC crd (xTrs tagTr lineR trXL L') (frAt frL L') (frRAt frRL
          L') (frShAt frSh L')
      (plainAt plainML L') σc) τL.1 e)) :
    MoveHomog par (localMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
      (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c τL
      (keyE ρ roleOf i (mapEntry toLetterL id e))) := by
  by_cases hchk : lawChk ρ roleOf lineR (tagSteps tagTr) c τL.1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (τL.2.2.getD 0 labDflt) (τL.2.2.getD 1 labDflt) = true
  · rw [localMoveL_keyE_pass_eq ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc c τL hchk i hi e he]
    exact hH _
  · obtain ⟨⟨k, p, a, z⟩, b, κ⟩ := e
    cases b
    · obtain rfl : k = 0 := he rfl
      simp [localMoveL, instLocalL, codeMove, MoveCode.decode, mapEntry, keyE, SMove.toMove, MoveHomog]
    · have hcell : tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc
          (keyE ρ roleOf i (mapEntry (toLetterL (N := N) (T := T) (d := d) (nJ := nJ)) id
            ((k, p, a, z), (true, κ)))).2.2 c τL = (zeroLc, 0) := by
        simp only [Bool.not_eq_true] at hchk
        simp only [tabLabc, tabLab, cellLc, hchk, Bool.false_eq_true, ↓reduceIte]
      have h0 := TabLc_zero tagTr lineR trXL eJ crd frL frRL frSh plainML σc
      simp only [localMoveL, instLocalL, mapEntry, id, ↓reduceIte, codeMove, MoveCode.decode, keyE]
      simp only [keyE, mapEntry, id] at hcell
      rw [hcell]
      split_ifs <;> simp [SMove.toMove, MoveHomog, HomogMat, h0]

variable (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config d) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N T.letters T.signature.coupons) (τ : Config d) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))

include hpar hfrL hfrRL hplainL in
/-- **The keyed programs over the labelled letters are homogeneous** at every labelled configuration. -/
theorem progsLc_homog (c : Fin (withReaders T.signature).coupons) :
    ∀ e ∈ progsLc ρ roleOf (d := d) (nJ := nJ) c, ∀ τL, MoveHomog par (localMoveL
      (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc)
      c τL e) := by
  intro e he τL
  induction c using Fin.addCases with
  | left c =>
    simp only [progsLc, couponsWithReaders, Fin.addCases_left, couponLLc, List.mem_mapIdx] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hi' : i < posBound ρ roleOf (d := d) :=
      lt_posBound ρ roleOf c (by simpa [couponLCP, couponLSP] using hi)
    refine localMoveL_keyE_homog ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par _ τL i hi' _
      (couponLCP_crossPlain ρ roleOf c _ (List.getElem_mem hi)) fun L' => ?_
    exact couponLCP_homog ρ roleOf crd (xTrs tagTr lineR trXL L') (frAt frL L') (frRAt frRL L') (frShAt frSh L')
        (plainAt plainML
        L') σc par parI hpar
      (fun sl v v₁ v₂ => hfrL sl v v₁ v₂ L') (fun sl τ h => hfrRL sl τ h L') (fun sl τ hsl => hplainL sl τ L'
          hsl) c _ (List.getElem_mem hi) _
  | right x =>
    simp only [progsLc, couponsWithReaders, Fin.addCases_right, readerLLc, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    refine localMoveL_keyE_homog ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par _ τL 0
      (NeZero.pos _) e₀ (readerLC_crossPlain ρ x e₀ he₀) fun L' => ?_
    exact readerLC_homog ρ crd (xTrs tagTr lineR trXL L') (frAt frL L') (frRAt frRL L') (frShAt frSh L') (plainAt
        plainML L') σc
      par parI hpar
      (fun sl v v₁ v₂ => hfrL sl v v₁ v₂ L') (fun sl τ h => hfrRL sl τ h L') (fun sl τ hsl => hplainL sl τ L'
          hsl) x e₀ he₀ _

variable (hcov : ∀ c, ρ.coupon (roleOf c) = c)

include hpar hfrL hfrRL hplainL hcov in
/-- **The strand evaluation program on the labelled template of the compiled layers**, read at two tuples of tags, is
the labelled template value, when the layers run from `[A]` to the empty word. -/
theorem strandValue_compiledTemplateSL (cfg : ConfigRule N W) (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (z : List (Fin d) × List (Fin d)) :
    (strandValueProgram Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
        ((compiledTemplateSL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
          (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups).map
          (instantiateRefL (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) z)) =
      refTemplateValueL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) par z
        (compiledTemplateSL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
          (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups) := by
  rw [← template_compiledRefExprL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
    (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups hfit]
  exact strandValue_templateL (sOf ρ) (progsLc ρ roleOf (d := d) (nJ := nJ)) Lp par
    (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh
        plainML σc)
    (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
    (ribbonFormAtL_cells ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par hcov)
    (progsLc_homog ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL) z
    (compiledRefExprL ρ cfg groups)

end Cells

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
