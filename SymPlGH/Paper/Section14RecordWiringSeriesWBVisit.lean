module

public import SymPlGH.Paper.Section14RecordWiringSeriesWBVisitRow
public import SymPlGH.Paper.Section14RecordWiringSeriesWBVac
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisit

/-!
# The host visit keeps the occurrences of the old nodes (Lemma 14.39 (b))

Under the hypotheses of `WBVisitPlusCover`, the host visit (`Record.visitRec`) keeps the record when the stack of the
deleted `Q` is empty, and otherwise writes its program after the one before and sends every occurrence of a node of
the program before it back to one of the same letter (`WBVisitOcc`, `wbVisitOcc_visitRec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked
open WBVisitKeys

section Spec

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)
  (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
  (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)

/-- **The host visit keeps the occurrences of the old nodes**, under the hypotheses of `WBVisitPlusCover`. -/
def WBVisitOcc (visitR : Record → ℕ → Record) : Prop :=
  Cat.FlatCat → Cat.FlatRename → Cat.FlatNew →
  KitLaws Kt letters decs → WhiteLaws Kt decs PM K.bank vac K.gen →
  ∀ ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f),
  ops.rotInv = true →
  MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) → K.DetachedLocal →
  (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt) (τ : NFTerm),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ] →
    DenotesE Kt K r nm e (clean (wbVacOut Kt vac st c d τ).1) → StageInv K letters r → r.FormsSound K Kt →
    DiskUnrotated K r nm (e d).val ((st.liftAt c).wbPsX Kt d) (wbVacOut Kt vac st c d τ).2.1
      ((wbVacOut Kt vac st c d τ).1.legWord
        (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst (wbVacOut Kt vac st c d τ).2.1)) →
    StackShape r nm (e d).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      ((st.liftAt c).wbPsX Kt d) →
    StackShape r nm (e (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (wbVacOut Kt vac st c d τ).2.1 →
    VisitShape r (e d).val (e (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      (wbVacOut Kt vac st c d τ).2.1 →
    ExprsTgtShape r.exprs → r.RotSides → PlusInv Cat K r ∧ FaceCover Cat K r →
      Record.OccRow Cat K r (visitR r (e d).val)

end Spec

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The host visit keeps the invariant of the expansion and the cover of the faces** (Theorem 14.10, Lemma 14.23),
when the operations of the kit rotate inverses, the catalogue covers the rotations, carries the currents past words
letter by letter, lists and spells the words of every program and lists the letters spelled. -/
theorem wbVisitOcc_visitRec
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) (hrc : Cat.RotCovered K ops₀) (htr : Cat.TransColour)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters)
    (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)) :
    WBVisitOcc Cat Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (Record.visitRec ops₀) := by
  intro hF hCat hNew laws wl _ _ hmc hK hbl Dt _ _ st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hs hFs _ _ hshY
    hvsh hTs hrs hP
  by_cases hps : stackWord (wbVacOut Kt vac st c d τ).2.1 = []
  · -- the empty stack: the visit keeps the record
    obtain ⟨vf, hsim, huc, -, -, hbS, hcS, -⟩ := wbVisitOut_visitFacts (K := K) laws wl hu hcl hp spot hoi h hexp
    obtain ⟨-, -, ⟨xy, hxy, -, hxy2⟩, -⟩ := wbVisitPlanOut_corners (K := K) laws wl hu hcl hp spot hoi h hexp
    obtain ⟨-, -, -, -, cnamec, -⟩ := h.wbClear_spec laws hoi
    set s := (wbVacOut Kt vac st c d τ).1 with hsdef
    set t := s.canon Kt with htdef
    have hS : s.S = (st.liftAt c).S := OState.S_of_base hbS
    have hden : DenotesE Kt K r nm e t := hD.of_similar hsim
    have htS : t.S = (st.liftAt c).S := hS
    have htc : t.cname = (st.liftAt c).cname := hcS
    have hb : t.base = (st.liftAt c).base := hbS
    have hL : ∀ x, (e (t.S.left x)).val = r.graph.left.getD (e x) 0 := hden.2.1.1
    have hR : ∀ x, (e (t.S.right x)).val = r.graph.right.getD (e x) 0 := hden.2.1.2.1
    have hN : ∀ x, t.black x = true → t.cname x = r.graph.cornerNames.getD (e x) 0 := hden.2.1.2.2.2.2.1
    rw [htS] at hL hR
    have hrnd : (r.vertexTrees.map Prod.fst).Nodup := by
      obtain ⟨vs, hp', hf⟩ := hden.2.1.2.2.2.2.2.1
      have key : ∀ (l : List (VRec Dt)) (m : List (ℕ × RTree)), List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
          (e v.root).val = w.1 ∧ CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm)) l m →
          m.map Prod.fst = l.map fun v => (e v.root).val := by
        intro l m h
        induction h with
        | nil => rfl
        | cons h _ ih => simp only [List.map_cons, ih, h.1]
      rw [key vs r.vertexTrees hf]
      have h1 : (vs.map VRec.root).Nodup :=
        (hp'.map VRec.root).nodup_iff.mpr (roots_nodup_of _ huc.records.vertNodup)
      have : (vs.map fun v => (e v.root).val) = (vs.map VRec.root).map fun x => (e x).val := by simp
      rw [this]
      exact h1.map fun a b hab => e.injective (Fin.ext hab)
    -- the names of the corners of the bigon
    have hkb : r.graph.cornerNames.getD (r.graph.mgKb (e d).val) 0 =
        ((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)) := by
      unfold DartCode.mgKb
      unfold DartCode.R
      rw [← hR d, DartCode.Linv_enum e hL, cnamec, ← htc]
      exact (hN _ (by rw [OState.black_of_base hb]; exact h.black_kb)).symm
    have hkz : r.graph.cornerNames.getD (r.graph.mgKz (e d).val) 0 =
        ((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)) := by
      unfold DartCode.mgKz
      rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL, cnamec, ← htc]
      exact (hN _ (by rw [OState.black_of_base hb]; exact h.black_kz)).symm
    have hF' : r.graph.F (e d).val = (e (SymPlGH.Decision.Even.Open.facePerm (st.liftAt c).S d)).val := by
      show r.graph.L (r.graph.R (e d).val) = _
      unfold DartCode.L DartCode.R
      rw [← hR d, ← hL ((st.liftAt c).S.right d)]
      rfl
    have hpsO : SymPlGH.Decision.Even.Open.stackWord (wbVisitPlanOut Kt vac st c d τ).ps = [] := by
      rw [← stackWord_rec_eq_open]; exact hps
    obtain ⟨⟨T, hRT, hST⟩, A, hRA, hA⟩ := hvsh
    have hT := hST.1 hps
    subst hT
    -- no stack on the stem
    have hq : r.hasQ (e d).val = false := by
      rw [Record.hasQ_eq]
      unfold Record.stemQ
      rw [hF']
      rcases hRT with h' | ⟨rest, h'⟩ <;> rw [h']
    rw [Record.visitRec_of_not_hasQ ops₀ hq]
    exact Record.OccRow.refl r
  · -- the context of the visit
    obtain ⟨C, hq⟩ := visitCtx_of laws wl hu hcl hp spot hoi h hexp hD hs hshY hvsh hps
    set V := r.wbVisitKeys (e d).val with hV
    have hvr : Record.visitRec ops₀ r (e d).val = V.visitRecord r ops₀ := by
      unfold Record.visitRec; rw [if_pos hq]
    have hdim : K.A.dim = Kt.dim := C.den.1
    have PL : PassLaws Kt letters := ⟨laws.magic, laws.mate⟩
    obtain ⟨hSR, -⟩ := visitRecord_stageInv (V := V) hs hFs C.visitSpot hK hdim PL hmc hbl ops₀ hrot₀
    obtain ⟨hFd, hpn, hlen, hpP, hRx⟩ := visitPipe_facts Cat hs hFs C.visitSpot hK hdim PL hmc hbl ops₀ hrot₀
    have hne : r.faces ≠ [] := by
      obtain ⟨outer, inner, hfaces, -⟩ := C.den.2.1.2.2.2.2.2.2.2
      rw [hfaces]; simp
    have hcovR := visitRecord_covered ops₀ hCat hK hrc C.visitSpot hs hP.1.covered
    have G := C.visitGeom
    have hkR : ((V.visitRecord r ops₀).trees.flatMap RTree.keys).Nodup := hSR.keysNodup
    have hO := visitRecord_occBack (Cat := Cat) ops₀ G C.baseFacts hs hSR hcovR hCat hNew hK htr hF
      hWL hOW hP.1 hP.2 hne hFd hpn hlen hpP hRx (visitKeyPerm_invol r V) (C.runs_slots ops₀ G Cat)
      (C.runs_cross ops₀ G) (C.runs_read ops₀) (C.runs_look ops₀ G hkR) (C.runs_nodes ops₀ G) (C.runs_node ops₀)
      (C.runs_inv ops₀ hkR)
    rw [hvr]
    obtain ⟨m₀, e₀⟩ := hpP 0 (Nat.zero_le _)
    obtain ⟨m, e⟩ := (hRx 0 (Nat.zero_le _)).program
    exact ⟨⟨m₀ ++ m, by rw [e, e₀, List.append_assoc]⟩, hO⟩

end SymPlGH.Paper.Section14Record
