module

public import SymPlGH.Paper.Section14PlusRotStartHA
public import SymPlGH.Paper.Section14PlusTextDiscRootData
public import SymPlGH.Paper.Section14PlusTransCurrentsRoot

/-!
# The valuation of the keys at the root lies in `RotStartA` (Lemma 14.36, with Lemma 14.43)

* Where the string of every rotation has a port, no key of the disc of the root with the seams is that of a reader at
  the source of an inclusion (`.rot i j (some _)`): node after node, the keys of the parts of the nodes are those of the
  local tensors and legs, of earlier parts, and of the maps of rotated forms, whose own keys of that form are none
  (`rotDiscKeysS_noSome`, `discKeys'_noSome`).
* No key of the expansion is that of a local tensor of a map of a rotated form in the disc (`textKeys_noRot`).
* So the valuation of the keys read at the root (`rootVal`) gives nothing at the readers at the sources of inclusions,
  and at a local tensor of a map of a rotated form the label of the disc moved back, which is the list `1` where the
  labels of those local tensors are (`rootVal_mem_rotStartA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

/-! ## No key of a reader at the source of an inclusion in the disc -/

section NoSome

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- A key that is not that of a reader at the source of an inclusion of a map of a rotated form. -/
def NoSomeKey (key : PlusVarKey) : Prop := ∀ i j o, key ≠ .rot i j (some o)

/-- **The own keys of a map of a rotated form in the disc with the seams are no keys of readers at the sources of
inclusions**, where the string of the rotation has a port. -/
theorem rotDiscKeysS_noSome {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hports : ∀ cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt → Cat.ports r.program cJ.1 ≠ [])
    {dk : List PlusVarKey} (hdk : ∀ key ∈ dk, NoSomeKey key) :
    ∀ key ∈ rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI i tR tL j k dk,
      NoSomeKey key := by
  intro key hk i' j' o hko
  subst hko
  unfold rotDiscKeysS at hk
  split at hk
  · rename_i lR lL lJ e2 e3 e4
    split at hk
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      split_ifs at hk with hn
      · split at hk
        · rename_i oR oL g1 g2
          have hnode : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt :=
            ⟨hi, lR, lL, lJ, e2, e3, e4, f1, f2, f3, f4, f5, hn⟩
          have hp : 0 < (Cat.ports r.program cJ.1).length :=
            List.length_pos_of_ne_nil (hports cJ cR cL cLt cRt hnode)
          have incl : ∀ {ji ja : ℕ} (s : Bool) {Yf uS uT : Word} {o' : Option (RotSide P)}, ji < 2 →
              SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT o' →
              PlusVarKey.rot i' j' (some o) ∉ rotSideInclKeys (Record.discLeg Cat K r) i ji s
                (Cat.ports r.program cJ.1).length o' := by
            intro ji ja s Yf uS uT o' hji hs hm
            cases o' with
            | none => simp [rotSideInclKeys] at hm
            | some sp =>
                obtain ⟨a, b, N, x, y, -, -, -, -, ha, -, -, -, -, -, rfl⟩ := hs
                simp only [rotSideInclKeys, ha] at hm
                rw [rotOccKeys_incl hi hji] at hm
                simp [rotInclKey, hp, hji] at hm
          have adj : ∀ {ji ja : ℕ} {Yf uS uT : Word} {o' : Option (RotSide P)}, 2 ≤ ja →
              SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT o' →
              PlusVarKey.rot i' j' (some o) ∉ rotSideAdjKeys (Record.discLeg Cat K r) i ja o' := by
            intro ji ja Yf uS uT o' hja hs hm
            cases o' with
            | none => simp [rotSideAdjKeys] at hm
            | some sp =>
                obtain ⟨a, b, N, x, y, -, -, -, -, ha, -, -, -, -, -, rfl⟩ := hs
                simp only [rotSideAdjKeys] at hm
                rw [rotOccKeys_adj hi hja] at hm
                simp at hm
          have seam : PlusVarKey.rot i' j' (some o) ∉ (seamOrder (rotPorts Cat r.program cJ.1).length oR.isSome
              oL.isSome).flatMap (fun sm => seamKeys i sm.1 sm.2 (seamCtrA sm.1 sm.2) (seamCtrI sm.1 sm.2)) := by
            intro hm
            obtain ⟨sm, -, hsm⟩ := List.mem_flatMap.mp hm
            simp [seamKeys] at hsm
          have hRs := rotSidePieces_spec Cat _ _ g1
          have hLs := rotSidePieces_spec Cat _ _ g2
          simp only [List.mem_append] at hk
          rcases hk with ((((h | h) | h) | h) | h) | h
          · exact incl true (by decide) hRs h
          · exact incl false (by decide) hLs h
          · exact seam h
          · exact adj (by decide) hLs h
          · exact adj (by decide) hRs h
          · exact hdk _ h i' j' o rfl
        · simp at hk
      · simp at hk
    · simp at hk
  · simp at hk

/-- The keys of the parts of a node have no key of a reader at the source of an inclusion. -/
abbrev KeyPartsNoSome (kp : KeyParts) : Prop :=
  (∀ key ∈ kp.disc, NoSomeKey key) ∧ (∀ key ∈ kp.body, NoSomeKey key) ∧ ∀ key ∈ kp.port, NoSomeKey key

theorem keyPartsNoSome_nil : KeyPartsNoSome (⟨[], [], []⟩ : KeyParts) :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem noSome_of_atLeg {key : PlusVarKey} (h : key.AtLeg) : NoSomeKey key := by
  intro i j o he
  subst he
  exact h

theorem noSome_append {l₁ l₂ : List PlusVarKey} (h₁ : ∀ key ∈ l₁, NoSomeKey key) (h₂ : ∀ key ∈ l₂, NoSomeKey key) :
    ∀ key ∈ l₁ ++ l₂, NoSomeKey key := by
  intro key hk
  rcases List.mem_append.mp hk with h | h
  · exact h₁ key h
  · exact h₂ key h

theorem keyPartsNoSome_ofDisc {l : List PlusVarKey} (h : ∀ key ∈ l, NoSomeKey key) :
    KeyPartsNoSome (KeyParts.ofDisc l) :=
  ⟨h, h, fun _ hk => by simp [KeyParts.ofDisc] at hk⟩

set_option maxHeartbeats 2000000 in
/-- **The keys of the parts of a node have no key of a reader at the source of an inclusion** when those of the
earlier nodes have none. -/
theorem nodeDiscKeys_noSome (legs : ℕ → Option (List Item × List Item)) (penv : ℕ → NodeParts P)
    (hports : ∀ i tR tL j k cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt →
      Cat.ports r.program cJ.1 ≠ [])
    (envK : ℕ → KeyParts) (henv : ∀ j, KeyPartsNoSome (envK j)) {i : ℕ} {e : ENode}
    (he : r.exprs.getD i (.cup 0) = e) :
    KeyPartsNoSome (nodeDiscKeys Cat r.program (Record.discLeg Cat K r) K legs
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) penv envK i e) := by
  have occ : ∀ i' j' u v, ∀ key ∈ occKeys (Record.discLeg Cat K r) i' j' u v, NoSomeKey key :=
    fun i' j' u v key hk => noSome_of_atLeg (occKeys_atLeg _ i' j' u v key hk)
  cases e with
  | fixed t s g => exact ⟨occ _ _ _ _, occ _ _ _ _, occ _ _ _ _⟩
  | fixedMap t s g => exact ⟨occ _ _ _ _, occ _ _ _ _, occ _ _ _ _⟩
  | cup p => exact keyPartsNoSome_nil
  | ident p => exact keyPartsNoSome_nil
  | juxt a b => exact ⟨noSome_append (henv a).1 (henv b).1, noSome_append (henv a).2.1 (henv b).2.1, fun _ h => by simp [nodeDiscKeys] at h⟩
  | mtensor a b =>
      exact ⟨noSome_append (henv a).1 (henv b).1, noSome_append (henv a).2.1 (henv b).2.1,
        noSome_append (henv a).2.2 (henv b).2.2⟩
  | placeCup p a n => exact ⟨(henv a).1, (henv a).1, (henv a).2.2⟩
  | rotate a n => exact keyPartsNoSome_ofDisc (henv a).1
  | close a n p => exact keyPartsNoSome_ofDisc (henv a).1
  | apply m a => exact keyPartsNoSome_ofDisc (noSome_append (henv a).2.2 (henv m).2.1)
  | mcomp a b =>
      simp only [nodeDiscKeys]
      split
      · split_ifs
        · exact keyPartsNoSome_ofDisc (henv a).1
        · exact keyPartsNoSome_ofDisc (noSome_append (henv a).2.2 (henv b).2.1)
      · exact keyPartsNoSome_ofDisc (noSome_append (henv a).2.2 (henv b).2.1)
  | scalar c a => exact henv a
  | bend a n => exact keyPartsNoSome_ofDisc (henv a).1
  | transport p w inv => exact keyPartsNoSome_nil
  | detached t w =>
      simp only [nodeDiscKeys]
      split
      · exact keyPartsNoSome_ofDisc fun key hk => noSome_of_atLeg (detKeys_atLeg Cat _ i _ t key hk)
      · exact keyPartsNoSome_nil
  | rotMap tR tL j k =>
      exact keyPartsNoSome_ofDisc (rotDiscKeysS_noSome he (hports i tR tL j k) (henv j).1)

theorem discKeysFrom_noSome (legs : ℕ → Option (List Item × List Item)) (penv : ℕ → NodeParts P)
    (hports : ∀ i tR tL j k cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt →
      Cat.ports r.program cJ.1 ≠ []) :
    ∀ (rest : List ENode) (i : ℕ) (acc : List KeyParts), r.exprs.drop i = rest →
      (∀ j, KeyPartsNoSome (acc.getD j ⟨[], [], []⟩)) →
      ∀ j, KeyPartsNoSome ((discKeysFrom Cat r.program (Record.discLeg Cat K r) K legs
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) penv i acc
          rest).getD j ⟨[], [], []⟩)
  | [], _, _, _, h => h
  | e :: rest, i, acc, hd, h => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have := congrArg (fun l => l[0]?) hd
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        rw [List.getD_eq_getElem?_getD, this]; rfl
      rw [discKeysFrom]
      refine discKeysFrom_noSome legs penv hports rest (i + 1) _ (by rw [← List.drop_drop, hd]; rfl) fun j => ?_
      have hn := nodeDiscKeys_noSome legs penv hports (fun j => acc.getD j ⟨[], [], []⟩) h he
      rcases Nat.lt_trichotomy j acc.length with hj | rfl | hj
      · rw [List.getD_append _ _ _ _ hj]; exact h j
      · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]; exact hn
      · rw [List.getD_eq_default _ _ (by simp; omega)]
        exact keyPartsNoSome_nil

/-- **No key of the disc of the node `root` with the seams is that of a reader at the source of an inclusion**,
where the string of every rotation has a port. -/
theorem discKeys'_noSome (cands : Bool → List Letter) (root : ℕ)
    (hports : ∀ i tR tL j k cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt →
      Cat.ports r.program cJ.1 ≠ []) :
    ∀ key ∈ Record.discKeys' Cat K cands r
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) root, NoSomeKey key :=
  (discKeysFrom_noSome (r.exprLegs K) _ hports r.exprs 0 [] rfl (fun j => by simp) root).1

end NoSome

/-! ## The valuation at the root -/

section Root

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d)

/-- **The valuation of the keys read at the root lies in `RotStartA c₁`**, where no key of the first text is that of a
local tensor of a map of a rotated form, no key of the second is that of a reader at the source of an inclusion, and at
the key of such a local tensor the label of the second text moved back is the list `1`. -/
theorem rootVal_mem_rotStartA (c₁ : Fin d) (ET ED : Expr S [] []) (psT psD : List ℕ) (kT kD : List PlusVarKey)
    (cz : Fin psT.length → Fin d) (cz' : Fin psD.length → Fin d)
    (hT : ∀ (v : Fin psT.length) i j o, kT[v.val]? ≠ some (.rot i j o))
    (hD : ∀ (v : Fin psD.length) i j o, kD[v.val]? ≠ some (.rot i j (some o)))
    (hone : ∀ (v : Fin psD.length) i j, kD[v.val]? = some (.rot i j none) → Dt.unmoveAt ED (psD.get v) (cz' v) = c₁) :
    rootVal Dt ET ED psT psD kT kD cz cz' ∈ RotStartA c₁ := by
  intro key
  unfold rootVal
  cases key with
  | rot i j o =>
      by_cases h1 : ∃ v : Fin psT.length, kT[v.val]? = some (.rot i j o)
      · obtain ⟨v, hv⟩ := h1
        exact absurd hv (hT v i j o)
      rw [dif_neg h1]
      by_cases h2 : ∃ v : Fin psD.length, kD[v.val]? = some (.rot i j o)
      · rw [dif_pos h2]
        cases o with
        | none =>
            rw [hone _ i j h2.choose_spec]
            simp [rotStartBox]
        | some o' => exact absurd h2.choose_spec (hD _ i j o')
      · rw [dif_neg h2]
        cases o <;> simp [rotStartBox]
  | _ => trivial

end Root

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
/-- **No variable of the closed text of the expansion has the key of a local tensor of a map of a rotated form in the
disc** (`.rot`). -/
theorem textKeys_noRot {r : Record} (t : PlusClosedText X Cp r) :
    ∀ (v : Fin t.ps.length) i j o, (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r)[v.val]? ≠
        some (.rot i j o) := by
  intro v i j o hv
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
      have h1 : (v : ℕ) < t.ps.length := v.2
      have h2 : t.ps.length = 0 := by rw [h0]; rfl
      omega
  | some x =>
      have hc : runText X Cp r = x := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [hox]; rfl
      have hT := textTrans_root (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) _ hox
      have hpsT : t.ps.length = (plusVarLeaves x).length := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc]
        exact plusVarCount_eq_length (S := (plusRD X (routeTyping X) (concExtra X)).signature) x
      have hy : ∃ y, (plusVarLeaves x)[v.val]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [← hpsT]; exact v.2)⟩
      obtain ⟨y, hy⟩ := hy
      exact forall₂_rel_getElem? hT v.val _ y hv hy

/-- **The valuation of the keys at the root lies in `RotStartA` at the list `1`** (the condition `hA` of E1 for the
bridge with the seams, `plusRunBridge'_e1`): at a record where the string of every rotation has a port, whenever the
labels of the disc at its local tensors of maps of rotated forms, moved back, are the list `1` (`hone`). -/
theorem plusRootVal_mem_rotStartA (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r)
    (hports : ∀ i tR tL j k cJ cR cL cLt cRt, RotNodeAt (recordKit X Cp.tagPeriod) r i tR tL j k cJ cR cL cLt cRt →
      (concreteCat X).ports r.program cJ.1 ≠ [])
    (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
    (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
    (hone : ∀ (v : Fin tD.ps.length) i j, (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
        (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root)[v.val]? =
          some (.rot i j none) →
      (plusPTData X (routeTyping X) (concExtra X)).unmoveAt tD.E (tD.ps.get v) (cz' v) =
        textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1) :
    rootVal (plusPTData X (routeTyping X) (concExtra X)) t.E tD.E t.ps tD.ps
      (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
        (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r)
      (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
        (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
          (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) cz cz' ∈
      RotStartA (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1) :=
  rootVal_mem_rotStartA _ _ _ _ _ _ _ _ _ _ (textKeys_noRot t)
    (fun v i j o hv => discKeys'_noSome cands root hports _ (List.mem_of_getElem? hv) i j o rfl) hone

end Route

end SymPlGH.Paper.Section14Record
