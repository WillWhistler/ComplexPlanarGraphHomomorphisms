module

public import SymPlGH.Paper.Section14PlusRotTextTLeaves
public import SymPlGH.Paper.Section14PlusTransReaderPair

/-!
# The currents of the keyed pairs of the expansion and of the disc with the seams (Lemma 14.36, with (NR4))

At the key `.trans i s m` the expansion reads the current `trF (D.drop m) M` undualled (`TransLeafT`), and the disc of
the root with the seams reads a current dualled (`TransLeafD`): at `m = 0` the current `N` of the wire of the source of
the side, at a seam `m ≥ 1` the current `M_m`. Both sides see the same map of a rotated form at the node `i`. Where the
disc has the side, its wire `a` is spelled `(N, true)`, so the expansion transports the side as a dual current, with the
current `M` carried back across the string `Y` of the ports `D = Q`: the string of `Q` is the dual of the string of the
ports `P` of the first items of the target of the map (`pws_dualPorts`), which is the string the disc carries back
across; the expansion transports `M` back to `N` past `D`; and the ports of the rotation are `D` where there is a
port. So the two readers read the two orientations of one current of a bank (`transLeaf_pair`).

No variable of the expansion has the key of a local tensor of a map of a rotated form in the disc, and no variable of
the disc the key of the reader of a transport; so every keyed pair whose key is at no leg and at no local tensor is a
pair of readers after a port of a side, and the kind indices are those of `(N, false)` and `(N, true)` for a current
`N` of a bank (`transCurrentsMatch_root'`, `TransCurrentsMatch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

section Pair

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

theorem trF_bank' (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M)) (ws : WordProgram) {M : ℕ}
    (hM : Cat.bank M) : ∀ D : List (ℕ × Bool), Cat.bank (Cat.trF ws D M)
  | [] => hM
  | _ :: L => hbank _ _ (trF_bank' hbank ws hM L)

theorem rotNodeAt_unique {i tR tL j k tR' tL' j' k' : ℕ} {cJ cR cL cLt cRt cJ' cR' cL' cLt' cRt' : List Item × List Item}
    (h : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt) (h' : RotNodeAt K r i tR' tL' j' k' cJ' cR' cL' cLt' cRt') :
    cJ' = cJ ∧ cR' = cR ∧ cL' = cL ∧ cLt' = cLt ∧ cRt' = cRt := by
  obtain ⟨hi, lR, lL, lJ, e1, e2, e3, f1, f2, f3, f4, f5, -⟩ := h
  obtain ⟨hi', lR', lL', lJ', e1', e2', e3', f1', f2', f3', f4', f5', -⟩ := h'
  rw [hi] at hi'
  injection hi' with h1 h2 h3 h4
  subst h1 h2 h3 h4
  rw [e1] at e1'; rw [e2] at e2'; rw [e3] at e3'
  cases e1'; cases e2'; cases e3'
  rw [f1] at f1'; rw [f2] at f2'; rw [f3] at f3'; rw [f4] at f4'; rw [f5] at f5'
  cases f1'; cases f2'; cases f3'; cases f4'; cases f5'
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The readers of the expansion and of the disc at a key `.trans i s m` read the two orientations of one current of a
bank.** -/
theorem transLeaf_pair (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M)) {i : ℕ} {s : Bool}
    {m : ℕ} {xT xD : CExpr P.R.signature} (hT : TransLeafT Cat K r i s m xT) (hD : TransLeafD Cat K r i s m xD) :
    ∃ c, Cat.bank c ∧ xT = .read (P.X.letterOf (c, false)) ∧ xD = .read (P.X.letterOf (c, true)) := by
  obtain ⟨tR, tL, j, k, cJ, cR, cL, cLt, cRt, hn, a, b, N, hw, -, hbr⟩ := hT
  obtain ⟨tR', tL', j', k', cJ', cR', cL', cLt', cRt', hn', a', b', N', hw', -, ha', -, hcase⟩ := hD
  obtain ⟨h1, h2, h3, h4, h5⟩ := rotNodeAt_unique hn hn'
  subst cJ' cR' cL' cLt' cRt'
  have haa : a' = a := by
    rw [hw] at hw'
    simpa [itemsWord, Item.word] using hw'.symm
  subst haa
  have hY : Cat.portsWord r.program (dualPorts (Cat.ports r.program cJ.1)) =
      WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)) :=
    pws_dualPorts (Cat := Cat) (ws := r.program) (Cat.ports r.program cJ.1)
  rcases hbr with ⟨ha, -, hbk, htr, -, hm, rfl⟩ | ⟨ha, -⟩
  · rw [ha'] at ha
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at ha
    subst ha
    rw [hY] at hbk htr ⊢
    rcases hcase with ⟨rfl, -, rfl⟩ | ⟨hm1, rfl⟩
    · refine ⟨N', ?_, ?_, rfl⟩
      · rw [← htr]; exact trF_bank' hbank r.program hbk _
      · rw [List.drop_zero, htr]
    · have hne : dualPorts (Cat.ports r.program cJ.1) ≠ [] := by
        intro h; rw [h] at hm; simp at hm
      have hrp : rotPorts Cat r.program cJ.1 = dualPorts (Cat.ports r.program cJ.1) := by
        unfold rotPorts; split <;> simp_all
      rw [hrp]
      exact ⟨_, trF_bank' hbank r.program hbk _, rfl, rfl⟩
  · rw [ha'] at ha
    simp at ha

end Pair

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option maxHeartbeats 2000000 in
/-- **The currents of the keyed pairs of the expansion and of the disc of the root with the seams** (Lemma 14.36):
at every keyed pair whose key is at no leg and at no local tensor, the disc reads a current `N` of a bank dualled and
the expansion reads it undualled (`TransCurrentsMatch`), with the keys `rotTextKeys` and `rotDiscKeysS` (the counters
`seamCtrA`, `seamCtrI`). -/
theorem transCurrentsMatch_root' (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root) :
    TransCurrentsMatch (X := X) (R := routeTyping X) (ex := concExtra X) (ET := t.E) (ED := tD.E) (psT := t.ps)
      (psD := tD.ps)
      (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
        (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r)
      (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
        (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) := by
  intro v v' key hv hkey hat
  -- the expansion of the root
  cases hox : (PlusCatalogue.plusFrom (concreteCat X) r.program
      ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r))
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none with
  | none =>
      have hc : runText X Cp r = .identity ((concreteCat X).emptyAddr r.program, false) := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have h0 := plusVarCount_expandVars _ _ _ t.hE
      rw [hc] at h0
      have h1 : (v' : ℕ) < t.ps.length := v'.2
      have h2 : t.ps.length = 0 := by rw [h0]; rfl
      omega
  | some x =>
      have hc : runText X Cp r = x := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have hT := textTrans_root (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) _ hox
      have hD := discDLeaf_root' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) cands root tD.Δ
        hroot
      have hpsT : t.ps.length = (plusVarLeaves x).length := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc]
        exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) x
      have hpsD : tD.ps.length =
          (plusVarLeaves (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length :=
        by
          rw [plusVarCount_expandVars _ _ _ tD.hE]
          exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) _
      obtain ⟨k₀, hk1, hk2⟩ := keyVarMap_key (psT := t.ps) (by rw [hpsT]; exact le_of_eq hT.length_eq.symm) hv
      rw [hkey] at hk1
      cases hk1
      have hyT : ∃ y, (plusVarLeaves x)[v'.val]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by rw [← hpsT]; exact v'.2)⟩
      have hyD : ∃ y, (plusVarLeaves (flatten (concreteCat X) r.program
          (tD.Δ.term (plusKinds (concreteCat X) r.program))))[v.val]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by rw [← hpsD]; exact v.2)⟩
      obtain ⟨yT, hyT⟩ := hyT
      obtain ⟨yD, hyD⟩ := hyD
      have rT := forall₂_rel_getElem? hT v'.val key yT hk2 hyT
      have rD := forall₂_rel_getElem? hD v.val key yD hkey hyD
      cases key with
      | occ _ _ => exact absurd trivial hat
      | leg _ _ _ _ => exact absurd trivial hat
      | transport _ => exact rD.2.elim
      | rot _ _ _ => exact rT.elim
      | trans i s m =>
          obtain ⟨c, hcb, rfl, rfl⟩ := transLeaf_pair (fun Y M h => trW_bank X Y h) rT rD.2
          refine ⟨c, hcb, ?_, ?_⟩
          · have := kindIdx_get_vars _ _ tD.hE (List.getElem?_eq_getElem v.2) hyD
            simp only [leafVarKind, kindCode] at this
            exact this
          · have h2 := kindIdx_get_vars _ _ t.hE (List.getElem?_eq_getElem v'.2) (by rw [hc]; exact hyT)
            simp only [leafVarKind, kindCode] at h2
            exact h2

end Route

end SymPlGH.Paper.Section14Record
