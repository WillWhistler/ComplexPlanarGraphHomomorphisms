module

public import SymPlGH.Even.Direct.TermRouteLaws
public import SymPlGH.Even.Direct.TermPar4Visits

/-!
# The data of the visited word nodes for the term tables

Lemmas 14.36 and 14.37, at the typed datum, read in the labelled frame of
Lemmas 13.25, 13.27, 13.28 and 14.37.

At every leaf of the text reached from the root by the walk at the lifts (`RowVisitsAt`), at the token of its root, the
facts of a word node for the term tables (`TermNodeFacts`) hold for its right lift, its expansion, its input selection
and its output at the tuples of the domain (`termNodeFacts_visit`): the program of the data of the token reads the
annotated tokens of the two, the two have no slot of a duplication (they are terms of the walk), they have the letters
of the input and the output words of the node, and at four tuples of the domain the fourth of which combines the first
three the input terms are keyed jointly (`par4_rowVisitsAt`), and so are the outputs (the leaves keep four terms keyed
jointly). So when the word nodes of the term tables are the leaves reached from the root, every word node has its
facts (`termNodes_of_visits`, the hypothesis `hall` of `TermRouteLaws`). The selections of the walk are those of any
representation by typed terms whose moves keep four terms keyed jointly (`Par4SelAlg`), the terms of the word nodes
being the terms of the selections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok)
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)

/-- **The output of the walk at a leaf is the output of the leaf.** -/
theorem outOL_leaf : ∀ (s : CExpr S), IsLeafC s → ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel),
    outOL code act inProgram outP ws AL HoutL s y off ρ σ = HoutL s y off ρ σ
  | .comp _ _, h, _, _, _, _ => h.elim
  | .tensor _ _, h, _, _, _, _ => h.elim
  | .occ _, _, _, _, _, _ => rfl
  | .read _, _, _, _, _, _ => rfl
  | .table _ _ _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _ => rfl
  | .cup _, _, _, _, _, _ => rfl
  | .cap _, _, _, _, _, _ => rfl
  | .select _, _, _, _, _, _ => rfl

end Leaves

section Visits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) {Context : Type} {bits : BitEncoding Context} {q : ℕ}
  (arity : Context → ℕ) (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (P : Context → DecoProgram) (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : (x : Context) → (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (D₀ : (x : Context) → (Fin (arity x) → Fin q) → DecoReading R₀) (κ : Context → ℕ → H)
  (𝔻 : (x : Context) → (Fin (arity x) → Fin q) → Prop)
  (visP : Program ((Context × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (tabP : Program Context (List (H × H)) bits (liftTableBits H))
  (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y))
  (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ x i u, TypesNode T lo (st x) (tw x) (P x) i u → TypesNode T lo (st x) (tw x) (P x) i (κ x i))
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : Context → CExpr R₀.signature → H)
  {X : Context → CompressedExpansion R₀.signature} (ws : Context → WordProgram)
  (hinP : ∀ x (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (X x) (ws x) c = some (E, ps) → inProgram x c = wordPerm T.σ E.1)
  (houtP : ∀ x (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (X x) (ws x) c = some (E, ps) → outP x c = wordPerm T.σ E.2.1)
  (hleafU : ∀ x (c : CExpr R₀.signature), IsLeafC c → (∀ k, c ≠ .occ k) →
    ∀ {E : Σ u v, OExpr R₀.signature u v} {qs : List ℕ}, CExpr.expandVars (X x) (ws x) c = some (E, qs) →
      wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
  (carries : Context → Fin R₀.signature.coupons → Bool) (island : Context → CExpr R₀.signature → Bool)
  (𝒜 : (x : Context) → Par4SelAlg lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) untyped hcount (κ x)
    hun)

set_option quotPrecheck false in
/-- The representation of the selected words at the reading of a tuple. -/
local notation "ALX" x:max z:max => (𝒜 x).A z

/-- **The facts of the walk at four tuples** that key the terms of the walk jointly (`par4_rowVisitsAt`): the values of
the decorations lie in `Γ`, have the twists `tw` and commute, a frame invariant `J` passes to the arms and gives the
letters of the outputs and four outputs keyed jointly at every leaf, and the root, with an expansion, the invariant and
the occurrence pairs, reads the empty word. -/
structure TermWalkPar4 (x : Context) (zs : Fin 4 → Fin (arity x) → Fin q)
    (HoutL : (z : Fin (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALX x z).Sel →
      (ALX x z).Sel)
    (J : H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ → Prop)
    (v₀ : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) : Prop where
  hΓ : ∀ w h, pv x (zs w) h ∈ Γ x
  hpvr : ∀ w h, (pv x (zs w) h).right = tw x h
  hpv4 : ∀ h, Comm4 hτ hq hop fun w => pv x (zs w) h
  hJc : ∀ (ρ : H) (f g : CExpr R₀.signature) (y : Fin 4 → List (Fin d)) (off : ℕ), J ρ (.comp f g) y off →
    J ρ f (fun w => (y w).take (nVars f)) off ∧ J ρ g (fun w => (y w).drop (nVars f)) (off + nWord f)
  hJt : ∀ (ρ : H) (f g : CExpr R₀.signature) (y : Fin 4 → List (Fin d)) (off : ℕ), J ρ (.tensor f g) y off →
    J (permLift (outP x g) ρ) f (fun w => (y w).take (nVars f)) off ∧
      J ρ g (fun w => (y w).drop (nVars f)) (off + nWord f)
  hletW : ∀ (s : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (X x) (ws x) s = some (E, ps) → ∀ (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
      (σ : (w : Fin 4) → (ALX x (zs w)).Sel) (w : Fin 4), J ρ s y off →
      ((ALX x (zs w)).den (σ w)).map Sigma.fst = E.1 →
        ((ALX x (zs w)).den (outOL code act (inProgram x) (outP x) (ws x) (ALX x (zs w)) (HoutL (zs w)) s (y w) off ρ
          (σ w))).map Sigma.fst = E.2.1
  hleaf4 : ∀ s : CExpr R₀.signature, IsLeafC s → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (X x) (ws x) s = some (E, ps) → ∀ (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
      (σ : (w : Fin 4) → (ALX x (zs w)).Sel), J ρ s y off →
      (∀ w, ((ALX x (zs w)).den (σ w)).map Sigma.fst = E.1) →
      Par4 lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (fun w => pv x (zs w)) (fun w => D₀ x (zs w)) untyped hcount
        (κ x) (permLift (inProgram x s) ρ) (fun w => pruneSel (typedDecoProgram T lo tl (P x)) ((𝒜 x).tm (zs w) (σ w))) →
        Par4 lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (fun w => pv x (zs w)) (fun w => D₀ x (zs w)) untyped
          hcount (κ x) (permLift (outP x s) ρ)
          (fun w => pruneSel (typedDecoProgram T lo tl (P x)) ((𝒜 x).tm (zs w) (HoutL (zs w) s (y w) off ρ (σ w))))
  hE₀ : ∃ E ps, CExpr.expandVars (X x) (ws x) v₀.node = some (E, ps)
  hJ₀ : J v₀.ρ v₀.node (fun w => v₀.y (zs w)) v₀.off
  hO₀ : OccPairs4 hτ (Γ x) hq hop code (inProgram x) (outP x) v₀.node (fun w => v₀.y (zs w)) v₀.ρ
  hσ₀ : ∀ w, (𝒜 x).tm (zs w) (v₀.σ (zs w)) = .lit []

include hlo hdual hmate hunlo hpos hsd hκ hinj hinP houtP hleafU in
/-- **The walk at a node reached from the root, at four tuples of the domain the fourth of which combines the first
three** (`par4_rowVisitsAt`): the node has an expansion, the frame invariant holds there and its input terms are keyed
jointly at the left lift of its input. -/
theorem termWalk_visit [RT.PrincipalReaders] (x : Context)
    (HoutL : (z : Fin (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALX x z).Sel →
      (ALX x z).Sel)
    (J : H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ → Prop)
    (v₀ : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d)
    (hlet : ∀ (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) HoutL (carries x) (island x) v₀ v q' →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ∀ z, 𝔻 x z → ((ALX x z).den (v.σ z)).map Sigma.fst = E.1)
    {zs : Fin 4 → Fin (arity x) → Fin q} (hD : ∀ w, 𝔻 x (zs w))
    (h4 : TermWalkPar4 lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ code inProgram outP
        (X := X) ws 𝒜 x zs HoutL J v₀)
    {v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) HoutL (carries x) (island x) v₀ v q') :
    (∃ E ps, CExpr.expandVars (X x) (ws x) v.node = some (E, ps)) ∧ J v.ρ v.node (fun w => v.y (zs w)) v.off ∧
      Par4 lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (fun w => pv x (zs w)) (fun w => D₀ x (zs w)) untyped
        hcount (κ x) (permLift (inProgram x v.node) v.ρ)
        (fun w => pruneSel (typedDecoProgram T lo tl (P x)) ((𝒜 x).tm (zs w) (v.σ (zs w)))) := by
  obtain ⟨hEv, hJv, -, hPv⟩ := par4_rowVisitsAt (lo := lo) (tl := tl) (loT := loT) (hτ := hτ) (st := st x)
    (tw := tw x) (P := P x) (Γ := Γ x) (hq := hq) (hop := hop) (pv := pv x) (D₀ := D₀ x) (untyped := untyped)
    (hcount := hcount) (κ := κ x) (hun := hun) (hlo := hlo) (hdual := hdual) (hmate := hmate) (hunlo := hunlo)
    (hpos := hpos) (hsd := hsd) (hκ := hκ x) (hinj := hinj) (code := code) (inProgram := inProgram x)
    (outP := outP x) (ws := ws x) (hinP := hinP x) (houtP := houtP x) (hleafU := hleafU x) (carries := carries x)
    (island := island x) (𝒜 x) zs h4.hΓ h4.hpvr h4.hpv4 HoutL J h4.hJc h4.hJt h4.hletW h4.hleaf4 v₀ h4.hE₀ h4.hJ₀ h4.hO₀
    h4.hσ₀ (fun v' q'' hv' _ _ hE' w => hlet v' q'' hv' hE' (zs w) (hD w)) v q' hv
  exact ⟨hEv, hJv, hPv⟩

include hlo hdual hmate hunlo hpos hsd hκ hinj hinP houtP hleafU in
/-- **The facts of a leaf reached from the root, at the token of its root** (for Lemma 12.4): its right lift,
its expansion, its input selection and its output at the tuples of the domain are the data of a word node for the term
tables, when the program of the data reads their annotated tokens there (`hvisW`), the inputs of the nodes reached from
the root have the letters of their input words (`hlet`), and the walk has its facts at any four tuples of the domain the
fourth of which combines the first three (`hP4`). -/
theorem termNodeFacts_visit [RT.PrincipalReaders] (x : Context)
    (HoutL : (z : Fin (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALX x z).Sel →
      (ALX x z).Sel)
    (J : (Fin 4 → Fin (arity x) → Fin q) → H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ → Prop)
    (v₀ : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d)
    (hlet : ∀ (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) HoutL (carries x) (island x) v₀ v q' →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ∀ z, 𝔻 x z → ((ALX x z).den (v.σ z)).map Sigma.fst = E.1)
    (hP4 : ∀ zs : Fin 4 → Fin (arity x) → Fin q, (∀ w, 𝔻 x (zs w)) → (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ code inProgram outP
        (X := X) ws 𝒜 x zs HoutL (J zs) v₀)
    {v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) HoutL (carries x) (island x) v₀ v q')
    (hleaf : IsLeafC v.node) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (X x) (ws x) v.node = some (E, ps))
    (hvisW : ∀ z, 𝔻 x z → visP.run ((x, List.ofFn z), EvenProg.rootAt q' v.node) =
      (v.ρ, encTyped T untyped (tabP.run x) ((𝒜 x).tm z (v.σ z)),
        encTyped T untyped (tabP.run x) ((𝒜 x).tm z (HoutL z v.node (v.y z) v.off v.ρ (v.σ z))))) :
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x
      (EvenProg.rootAt q' v.node)
      ⟨v.ρ, E, fun z => (𝒜 x).tm z (v.σ z), fun z => (𝒜 x).tm z (HoutL z v.node (v.y z) v.off v.ρ (v.σ z))⟩ := by
  have hrow := fun (zs : Fin 4 → Fin (arity x) → Fin q) (hD : ∀ w, 𝔻 x (zs w))
      (hop3 : ∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) =>
    termWalk_visit lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 hlo hdual hmate hunlo hpos hsd
      hκ hinj code inProgram outP ws hinP houtP hleafU carries island 𝒜 x HoutL (J zs) v₀ hlet
      (zs := zs) hD (hP4 zs hD hop3) hv
  refine ⟨hvisW, fun z _ => (𝒜 x).noDup_tm z (v.σ z), fun z _ => (𝒜 x).noDup_tm z (HoutL z v.node (v.y z) v.off v.ρ
    (v.σ z)), fun z hz => ?_, fun z hz => ?_, fun zs hD hop3 => ?_, fun zs hD hop3 => ?_⟩
  · rw [← (𝒜 x).den_tm]
    exact hlet v q' hv hE z hz
  · let zs : Fin 4 → Fin (arity x) → Fin q := fun _ => z
    have hD : ∀ w, 𝔻 x (zs w) := fun _ => hz
    have hop3 : ∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i) := fun i => (hop.malTsev.2 (z i) (z i)).symm
    have h := (hP4 zs hD hop3).hletW v.node hE (fun w => v.y (zs w)) v.off v.ρ (fun w => v.σ (zs w)) 0
      (hrow zs hD hop3).2.1 (hlet v q' hv hE z hz)
    rw [outOL_leaf code act (inProgram x) (outP x) (ws x) (ALX x z) (HoutL z) v.node hleaf, (𝒜 x).den_tm] at h
    exact h
  · have h := (hrow zs hD hop3).2.2
    rw [hinP x v.node hE, permLift_wordPerm] at h
    exact h
  · have h := (hP4 zs hD hop3).hleaf4 v.node hleaf hE (fun w => v.y (zs w)) v.off v.ρ (fun w => v.σ (zs w))
      (hrow zs hD hop3).2.1 (fun w => hlet v q' hv hE (zs w) (hD w)) (hrow zs hD hop3).2.2
    rw [houtP x v.node hE, permLift_wordPerm] at h
    exact h

include hlo hdual hmate hunlo hpos hsd hκ hinj hinP houtP hleafU in
/-- **Every word node of the term tables has its facts** (the hypothesis `hall` of `TermRouteLaws`), when the word
nodes are leaves reached from the root at the tokens of their roots (`hvisTok`), with the hypotheses of
`termNodeFacts_visit` at every context and a tuple of the domain at every context. -/
theorem termNodes_of_visits [RT.PrincipalReaders] (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
    (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
    (HoutL : (x : Context) → (z : Fin (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H →
      (ALX x z).Sel → (ALX x z).Sel)
    (J : (x : Context) → (Fin 4 → Fin (arity x) → Fin q) → H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ →
      Prop)
    (v₀ : (x : Context) → RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d)
    (hlet : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ∀ z, 𝔻 x z → ((ALX x z).den (v.σ z)).map Sigma.fst = E.1)
    (hP4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, 𝔻 x (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ code inProgram outP
        (X := X) ws 𝒜 x zs (HoutL x) (J x zs) (v₀ x))
    (hvisW : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        IsLeafC v.node → ∀ z, 𝔻 x z → visP.run ((x, List.ofFn z), EvenProg.rootAt q' v.node) =
          (v.ρ, encTyped T untyped (tabP.run x) ((𝒜 x).tm z (v.σ z)),
            encTyped T untyped (tabP.run x) ((𝒜 x).tm z (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z)))))
    (hvisTok : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true →
      ∃ (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
        RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' ∧
          IsLeafC v.node ∧ p = EvenProg.rootAt q' v.node)
    (z₀ : (x : Context) → Fin (arity x) → Fin q) (hD0 : ∀ x, 𝔻 x (z₀ x)) :
    ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∃ nd : TermNodeData arity x,
      TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd := by
  intro x p hp hw
  obtain ⟨v, q', hv, hleaf, rfl⟩ := hvisTok x p hp hw
  have hop3 : ∀ i, (fun _ : Fin 4 => z₀ x) 3 i = op ((fun _ : Fin 4 => z₀ x) 0 i) ((fun _ : Fin 4 => z₀ x) 1 i)
      ((fun _ : Fin 4 => z₀ x) 2 i) := fun i => (hop.malTsev.2 (z₀ x i) (z₀ x i)).symm
  obtain ⟨⟨E, ps, hE⟩, -⟩ := termWalk_visit lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 hlo hdual
    hmate hunlo hpos hsd hκ hinj code inProgram outP ws hinP houtP hleafU carries island 𝒜 x (HoutL x) (J x _) (v₀ x)
    (hlet x) (fun _ => hD0 x) (hP4 x _ (fun _ => hD0 x) hop3) hv
  exact ⟨_, termNodeFacts_visit lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP hlo hdual
    hmate hunlo hpos hsd hκ hinj code inProgram outP ws hinP houtP hleafU carries island 𝒜 x (HoutL x) (J x) (v₀ x)
    (hlet x) (hP4 x) hv hleaf hE (fun z hz => hvisW x v q' hv hleaf z hz)⟩

variable {r : ℕ}

variable (lensP : Program Context (List ℕ) bits (listBitEncoding NB))
  (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (z0P : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)))
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (memLabProgram : Program (Context × (((ℕ × Bool) × H) × (RT.Perms × H))) (Fin r)
    (prodBitEncoding bits (memDataBits RT H)) (finBitEncoding r))
  (refVals : List (Fin r)) (dflt : Fin r)

variable (htab : ∀ x z, TabReads T untyped (typedDecoProgram T lo tl (P x))
    (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (tabP.run x))
  (hlens : ∀ x a, (lensP.run x).getD a 0 = (typedDecoProgram T lo tl (P x)).len a)
  (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
  (z₀ : (x : Context) → Fin (arity x) → Fin q) (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
  (hD0 : ∀ x, 𝔻 x (z₀ x))

variable (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (W K FL RS : LabelSegment bits q r arity)
  (hmemP : ∀ x d, memLabProgram.run (x, d) = memLabOf lo tl loT hτ (st x) (tw x) (P x) (Γ x) gs pairVal d)

variable {laws : RT.Laws} {M : MoritaLines RT laws}
  (hlineE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd →
      ∀ a ∈ nd.E.1 ++ nd.E.2.1, ∀ l, M.isLine (T.lo l a))
  (hsortE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd →
      (∀ r ∈ (nd.σin (z₀ x)).refs, TabNodeSorts T lo (st x) (P x) (addrNode H r.1)) ∧
        ∀ r ∈ (nd.σout (z₀ x)).refs, TabNodeSorts T lo (st x) (P x) (addrNode H r.1))

variable (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
  (hrc : ∀ a, 0 < RT.readerCount a)

variable (VC : WordClasses T M) (reached : H → Fin M.blocks → Prop) (ok : H → Fin M.blocks → Bool)
  (hok : ∀ l c, ok l c = true → reached l c) (hvis : ∀ l c, reached l c → (VC.classOf l c).isSome)
  (hrep : ∀ K', ok (VC.rep K').1 (VC.rep K').2 = true) {nH nG : ℕ} (eH : H ≃ Fin nH)
  (eG : RT.Perms ⋊[actHom hτ.act hτ.mul] H ≃ Fin nG) (L0 B : Context → ℕ) (pre : Context → FoldDefs r)
  (hB : ∀ x, (fibreDefs id (labelsRds W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)).length ≤ B x)
  (hL0 : ∀ x, L0 x + (typedDecoProgram T lo tl (P x)).length * tabWidth VC nH nG ≤ B x)
  (hpre : ∀ x j (hj : j < (termDefs VC eH eG (L0 x) (B x) ok (labelsRds W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) gs slotVal pairVal
      (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
        (fun x p => termPbAt T untyped visP tabP lensP x (z0P.run x) p)
            (fun x => (kTermProgram arity W K FL).run x) x)).length),
    ∃ h' : B x + j < (pre x).length, (pre x)[B x + j] =
      (termDefs VC eH eG (L0 x) (B x) ok (labelsRds W K
        (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
          lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) gs slotVal pairVal
        (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
          (fun x p => termPbAt T untyped visP tabP lensP x (z0P.run x) p) (fun x => (kTermProgram arity W K FL).run x) x))[j])
  (hrel0 : ∀ x, ∀ j < (fibreDefs id (labelsRds W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)).length,
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) (pre x) j =
      FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K
        (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
          lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)
        (fibreDefs id (labelsRds W K
          (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
            lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)) j)
  (hrelT : ∀ x, ∀ i < (typedDecoProgram T lo tl (P x)).length, ∀ b l m c Kc,
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) (pre x)
      (tabIdx VC eH eG (L0 x) i b l m c Kc) = fun z =>
      typedTabOk T lo (st x) (tw x) (P x) (Γ x) reached i b l m c = true ∧
        wordTab VC (typedDecoProgram T lo tl (P x))
          (fun z => tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (𝔻 x)
          (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (P x))) i b l m.left c Kc z)

set_option quotPrecheck false in
/-- The segment of the terms. -/
local notation "TS" => termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP lensP
    memLabProgram
  (gs.map pairVal) dflt

set_option quotPrecheck false in
/-- The segments after the island cores. -/
local notation "FS" => FL.append ((TS).append RS)

include htab hlens hr hz0 hD0 hmemP hlineE hsortE hgs hslot hpair hrc hok hvis hrep hB hL0 hpre hrel0 hrelT hpos hsd hκ
  hinj hinP houtP hleafU hlo hdual hmate hunlo in
/-- **The table of the input of a leaf reached from the root in the fold** (Lemma 14.36): at the key
`(c, K)` of the root
of its input comb, read at the token of its root, the tuples of the domain at which the condition holds at the right
lift of the node and the selected word of its input selection, typed from the left lift of its input word, carries `c`
into the class `K` there, when the lines are closed under the dual (`termTab_root_in` at the facts of the node,
`termNodeFacts_visit`). -/
theorem termTab_visit_in [RT.PrincipalReaders] (HoutL : (x : Context) → (z : Fin
    (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) →
      ℕ → H → (ALX x z).Sel → (ALX x z).Sel)
    (J : (x : Context) → (Fin 4 → Fin (arity x) → Fin q) → H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ →
      Prop)
    (v₀ : (x : Context) → RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d)
    (hlet : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ∀ z, 𝔻 x z → ((ALX x z).den (v.σ z)).map Sigma.fst = E.1)
    (hP4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, 𝔻 x (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ code inProgram outP
        (X := X) ws 𝒜 x zs (HoutL x) (J x zs) (v₀ x))
    (hvisW : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        IsLeafC v.node → ∀ z, 𝔻 x z → visP.run ((x, List.ofFn z), EvenProg.rootAt q' v.node) =
          (v.ρ, encTyped T untyped (tabP.run x) ((𝒜 x).tm z (v.σ z)),
            encTyped T untyped (tabP.run x) ((𝒜 x).tm z (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z)))))
    (hvisTok : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true →
      ∃ (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
        RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' ∧
          IsLeafC v.node ∧ p = EvenProg.rootAt q' v.node)
    {x : Context} {v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v
      q')
    (hleaf : IsLeafC v.node) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (X x) (ws x) v.node = some (E, ps))
    (hp : EvenProg.rootAt q' v.node < (rangeTP.run x).length) (hw : wordP.run (x, EvenProg.rootAt q' v.node) = true)
    (hdl : ∀ y, (∀ l, M.isLine (T.lo l (lo y))) → ∀ l, M.isLine (T.lo l (lo (dualLetter y))))
    (c : Fin M.blocks) (Kc : Fin VC.classes) (z : Fin (arity x) → Fin q) :
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x)
        (termIdx VC (B x) ((termInProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run
          (x, EvenProg.rootAt q' v.node)) c Kc) z ↔
      ok v.ρ c = true ∧ 𝔻 x z ∧
        (M.leftOf (T.selWord readers hreaders ((ALX x z).den (v.σ z)) (leftLift T.σ E.1 v.ρ)) c).bind
          (VC.classOf (leftLift T.σ E.1 v.ρ)) = some Kc := by
  rw [(𝒜 x).den_tm]
  exact termTab_root_in lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP
    z0P
    slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0
    (termNodes_of_visits lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP hlo hdual hmate
      hunlo hpos hsd hκ hinj code inProgram outP ws hinP houtP hleafU carries island 𝒜 rangeTP wordP HoutL J v₀ hlet hP4
      hvisW hvisTok z₀ hD0)
    pairVal gs W K FL RS hmemP hlineE hsortE hlo hdual hmate hunlo hsd hgs hslot hpair hrc VC reached ok hok hvis hrep
    eH eG
    L0 B pre hB hL0 hpre hrel0 hrelT hp hw
    (termNodeFacts_visit lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP hlo hdual hmate
      hunlo hpos hsd hκ hinj code inProgram outP ws hinP houtP hleafU carries island 𝒜 x (HoutL x) (J x) (v₀ x) (hlet x)
      (hP4 x) hv hleaf hE (fun z hz => hvisW x v q' hv hleaf z hz)) hdl c Kc z

include htab hlens hr hz0 hD0 hmemP hlineE hsortE hgs hslot hpair hrc hok hvis hrep hB hL0 hpre hrel0 hrelT hpos hsd hκ
  hinj hinP houtP hleafU hlo hdual hmate hunlo in
/-- **The table of the input of a leaf reached from the root in the fold** (Lemma 14.36): at the key
`(c, K)` of the root
of its input comb, read at the token of its root, the tuples of the domain at which the condition holds at the right
lift of the node and the selected word of its input selection, typed from the left lift of its input word, carries `c`
into the class `K` there, when the lines are closed under the dual (`termTab_root_out` at the facts of the node,
`termNodeFacts_visit`). -/
theorem termTab_visit_out [RT.PrincipalReaders] (HoutL : (x : Context) → (z : Fin
    (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) →
      ℕ → H → (ALX x z).Sel → (ALX x z).Sel)
    (J : (x : Context) → (Fin 4 → Fin (arity x) → Fin q) → H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ →
      Prop)
    (v₀ : (x : Context) → RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d)
    (hlet : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ∀ z, 𝔻 x z → ((ALX x z).den (v.σ z)).map Sigma.fst = E.1)
    (hP4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, 𝔻 x (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ code inProgram outP
        (X := X) ws 𝒜 x zs (HoutL x) (J x zs) (v₀ x))
    (hvisW : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        IsLeafC v.node → ∀ z, 𝔻 x z → visP.run ((x, List.ofFn z), EvenProg.rootAt q' v.node) =
          (v.ρ, encTyped T untyped (tabP.run x) ((𝒜 x).tm z (v.σ z)),
            encTyped T untyped (tabP.run x) ((𝒜 x).tm z (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z)))))
    (hvisTok : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true →
      ∃ (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
        RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' ∧
          IsLeafC v.node ∧ p = EvenProg.rootAt q' v.node)
    {x : Context} {v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v
      q')
    (hleaf : IsLeafC v.node) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (X x) (ws x) v.node = some (E, ps))
    (hp : EvenProg.rootAt q' v.node < (rangeTP.run x).length) (hw : wordP.run (x, EvenProg.rootAt q' v.node) = true)
    (hdl : ∀ y, (∀ l, M.isLine (T.lo l (lo y))) → ∀ l, M.isLine (T.lo l (lo (dualLetter y))))
    (c : Fin M.blocks) (Kc : Fin VC.classes) (z : Fin (arity x) → Fin q) :
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x)
        (termIdx VC (B x) ((termOutProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run
          (x, EvenProg.rootAt q' v.node)) c Kc) z ↔
      ok v.ρ c = true ∧ 𝔻 x z ∧
        (M.leftOf (T.selWord readers hreaders ((ALX x z).den (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z)))
          (leftLift T.σ E.2.1 v.ρ)) c).bind (VC.classOf (leftLift T.σ E.2.1 v.ρ)) = some Kc := by
  rw [(𝒜 x).den_tm]
  exact termTab_root_out lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP lensP rangeTP wordP
    z0P
    slotVal memLabProgram dflt htab hlens hr z₀ hz0 hD0
    (termNodes_of_visits lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP hlo hdual hmate
      hunlo hpos hsd hκ hinj code inProgram outP ws hinP houtP hleafU carries island 𝒜 rangeTP wordP HoutL J v₀ hlet hP4
      hvisW hvisTok z₀ hD0)
    pairVal gs W K FL RS hmemP hlineE hsortE hlo hdual hmate hunlo hsd hgs hslot hpair hrc VC reached ok hok hvis hrep
    eH eG
    L0 B pre hB hL0 hpre hrel0 hrelT hp hw
    (termNodeFacts_visit lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP hlo hdual hmate
      hunlo hpos hsd hκ hinj code inProgram outP ws hinP houtP hleafU carries island 𝒜 x (HoutL x) (J x) (v₀ x) (hlet x)
      (hP4 x) hv hleaf hE (fun z hz => hvisW x v q' hv hleaf z hz)) hdl c Kc z

end Visits

end SymPlGH.Record.Direct
