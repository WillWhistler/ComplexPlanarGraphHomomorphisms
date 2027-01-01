module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksUnits
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLegs

/-!
# The new variables of the expansion of a detached tree (Lemma 14.37)

Every variable of the expansion of a detached tree stands in a local tensor with chains of legs (`unitsOnly_nodePlus`):
the frames carry no variable. The local tensors of the expansions with two choices of the legs are the same local
tensors at the same numbers, each with its legs (`treeMap_unitList`). With readers on the added legs only the target
legs of the listed readouts change, so the island sites refine along the new variables of the expansion
(`islandSitesB_detached_refF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Frames

variable {n : ℕ} {S : CouponSignature n}

theorem unitsOnly_of_varKinds_nil : ∀ c : CExpr S, CExpr.varKinds c = [] → UnitsOnly c
  | .comp f g, h => by
      simp only [CExpr.varKinds, List.append_eq_nil_iff] at h
      by_cases hg : ∃ k g', g = .comp (.occ k) g'
      · obtain ⟨k, g', rfl⟩ := hg
        simp [CExpr.varKinds] at h
      · rw [unitsOnly_comp_of_not fun k g' e => hg ⟨k, g', e⟩]
        exact ⟨unitsOnly_of_varKinds_nil f h.1, unitsOnly_of_varKinds_nil g h.2⟩
  | .tensor f g, h => by
      simp only [CExpr.varKinds, List.append_eq_nil_iff] at h
      exact ⟨unitsOnly_of_varKinds_nil f h.1, unitsOnly_of_varKinds_nil g h.2⟩
  | .occ _, h => by simp [CExpr.varKinds] at h
  | .read _, h => by simp [CExpr.varKinds] at h
  | .select _, h => by show List.length _ = 0; rw [h]; rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .table _ _ _, _ => rfl

end Frames

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- A leg carrying one variable at most. -/
def LegOne (l : CExpr P.R.signature) : Prop := legPiece l = true ∧ nVars l = if isReadLeg l then 1 else 0

theorem legOne_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    LegOne (Cat.stdLegS ws sel starts i j o a) := by
  unfold LegOne PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  by_cases h1 : sel i j o <;> by_cases h2 : starts i j o <;> simp [h1, h2, legPiece, isReadLeg, nVars, CExpr.varKinds]

theorem legChainOne_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (h : ∀ o a, LegOne (lg o a)) :
    ∀ (o : ℕ) (w : Word), LegChainOne (Cat.readsAt ws lg o w)
  | _, [] => trivial
  | o, a :: rest => ⟨h o a, legChainOne_readsAt lg h (o + 1) rest⟩

theorem unitsOnly_wrapOcc (lg : ℕ → Letter → CExpr P.R.signature) (h : ∀ o a, LegOne (lg o a))
    (k : Fin P.R.signature.coupons) (u v : Word) : UnitsOnly (Cat.wrapOcc ws lg k u v) :=
  ⟨isLegChain_readsAt Cat ws lg (fun o a => (h o a).1) 0 u, isLegChain_readsAt Cat ws lg (fun o a => (h o a).1) _ v,
    legChainOne_readsAt Cat ws lg h 0 u, legChainOne_readsAt Cat ws lg h _ v⟩

theorem not_occComp_tensor {S' : CouponSignature P.R.letters} (a b : CExpr S') :
    ∀ k g', CExpr.tensor a b ≠ .comp (.occ k) g' := fun _ _ e => by cases e

theorem not_occComp_comp_tensor {S' : CouponSignature P.R.letters} (a b c : CExpr S') :
    ∀ k g', CExpr.comp (.tensor a b) c ≠ .comp (.occ k) g' := fun _ _ e => by cases e

/-- **A frame around an expression whose variables stand in local tensors.** -/
theorem unitsOnly_frame {A B C D E G inner : CExpr P.R.signature} (hA : CExpr.varKinds A = [])
    (hB : CExpr.varKinds B = []) (hC : CExpr.varKinds C = []) (hD : CExpr.varKinds D = []) (hE : CExpr.varKinds E = [])
    (hG : CExpr.varKinds G = []) (hin : UnitsOnly inner) :
    UnitsOnly (.comp (.tensor A B) (.comp (.tensor C D) (.tensor E (.tensor inner G)))) := by
  rw [unitsOnly_comp_of_not (not_occComp_comp_tensor _ _ _), unitsOnly_comp_of_not (not_occComp_tensor _ _)]
  exact ⟨⟨unitsOnly_of_varKinds_nil _ hA, unitsOnly_of_varKinds_nil _ hB⟩,
    ⟨unitsOnly_of_varKinds_nil _ hC, unitsOnly_of_varKinds_nil _ hD⟩, unitsOnly_of_varKinds_nil _ hE, hin,
    unitsOnly_of_varKinds_nil _ hG⟩

variable {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ} (hlo : ∀ j o a, LegOne (leg i j o a))

include hlo in
theorem unitsOnly_readoutMap (s : Bool) (k : ℕ) :
    ∀ (dd p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws leg i s k dd p j = some c → UnitsOnly c
  | 0, _, j, c, hc => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hc
      obtain ⟨kk, -, rfl⟩ := hc
      exact unitsOnly_wrapOcc Cat ws _ (hlo j) _ _ _
  | dd + 1, p, j, c, hc => by
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨xz, -, inner, hin, rfl⟩ := hc
      exact unitsOnly_frame rfl rfl (varKinds_crossRight Cat ws _ _ _) rfl rfl rfl
        (unitsOnly_readoutMap s k dd xz.2 j inner hin)

include hlo in
mutual
theorem unitsOnly_treeMap (s : Bool) : ∀ (t : RTree) (j : ℕ) (e : CExpr P.R.signature × ℕ),
    Cat.treeMap ws leg i s t j = some e → UnitsOnly e.1
  | .equality cs, j, e, h => by
      simp only [PlusCatalogue.treeMap] at h
      exact unitsOnly_forestMap s cs j e h
  | .crossing _ p inv c, j, e, h => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      exact unitsOnly_frame rfl rfl (varKinds_crossRight Cat ws _ _ _) rfl rfl rfl
        (unitsOnly_treeMap s c j cj hcj)
  | .readout _ k p dd, j, e, h => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      exact unitsOnly_readoutMap Cat ws hlo s k dd p j c hc
  | .corner _, _, _, h => by simp [PlusCatalogue.treeMap] at h

theorem unitsOnly_forestMap (s : Bool) : ∀ (cs : RForest) (j : ℕ) (e : CExpr P.R.signature × ℕ),
    Cat.forestMap ws leg i s cs j = some e → UnitsOnly e.1
  | .nil, _, _, h => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, h => by
      simp only [PlusCatalogue.forestMap] at h
      exact unitsOnly_treeMap s t j e h
  | .cons t (.cons t' rest), j, e, h => by
      simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hdup
      obtain ⟨kd, -, rfl⟩ := hdup
      rw [unitsOnly_comp_of_not (not_occComp_tensor _ _)]
      exact ⟨unitsOnly_wrapOcc Cat ws _ (hlo j) _ _ _, unitsOnly_forestMap s (.cons t' rest) tj.2 rj hrj,
        unitsOnly_treeMap s t (j + 1) tj htj⟩
end

include hlo in
/-- **Every variable of the expansion of a detached tree stands in a local tensor with chains of legs.** -/
theorem unitsOnly_nodePlus (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (env : ℕ → Option (CExpr P.R.signature)) {t : RTree} {w : ℕ} {c : CExpr P.R.signature}
    (h : Cat.nodePlus ws leg K legs env i (.detached t w) = some c) : UnitsOnly c := by
  simp only [PlusCatalogue.nodePlus] at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
    simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hincl hone htwo
    obtain ⟨ki, -, rfl⟩ := hincl
    obtain ⟨k₁, -, rfl⟩ := hone
    obtain ⟨k₂, -, rfl⟩ := htwo
    rw [unitsOnly_comp_of_not (not_occComp_comp_tensor _ _ _), unitsOnly_comp_of_not (not_occComp_comp_tensor _ _ _),
      unitsOnly_comp_of_not (not_occComp_tensor _ _)]
    refine ⟨unitsOnly_wrapOcc Cat ws _ (hlo 0) _ _ _, ⟨rfl, ?_, rfl⟩, ⟨rfl, unitsOnly_of_varKinds_nil _
      (varKinds_crossLeft Cat ws _ _ _)⟩, unitsOnly_wrapOcc Cat ws _ (hlo _) _ _ _,
      unitsOnly_of_varKinds_nil _ (varKinds_idPorts Cat ws _)⟩
    rw [unitsOnly_comp_of_not (treeMap_not_occComp Cat ws _ t 2 tm htm)]
    exact ⟨unitsOnly_wrapOcc Cat ws _ (hlo 1) _ _ _, unitsOnly_treeMap Cat ws hlo _ t 2 tm htm⟩
  · cases h

/-! ## The local tensors of a tree with two choices of the legs -/

/-- **The local tensor with its legs** at the number `e.1`, with the coupon `e.2.1` and the words `e.2.2`. -/
def unitAtLeg (lg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (e : ℕ × Fin P.R.signature.coupons × Word × Word) :
    WrapUnit P.R.signature :=
  (e.2.1, legFlagsOf (fun o a => isReadLeg (lg i e.1 o a)) 0 e.2.2.1,
    legFlagsOf (fun o a => isReadLeg (lg i e.1 o a)) e.2.2.1.length e.2.2.2)

/-- **A local tensor of a tree**: an entry of its local words, an equality tensor of three legs or a listed readout. -/
def TreeEntry (s : Bool) (L : List (ℕ × Word × Word)) (e : ℕ × Fin P.R.signature.coupons × Word × Word) : Prop :=
  (e.1, e.2.2) ∈ L ∧
    ((Cat.eqDup s = some e.2.1 ∧ e.2.2 = ([Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]))
      ∨ ∃ k, Cat.readout s k = some e.2.1 ∧ e.2.2 = ([Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)))

theorem TreeEntry.mono {s : Bool} {L L' : List (ℕ × Word × Word)} (h : ∀ x ∈ L, x ∈ L')
    {e : ℕ × Fin P.R.signature.coupons × Word × Word} (he : TreeEntry Cat s L e) : TreeEntry Cat s L' e :=
  ⟨h _ he.1, he.2⟩

theorem wrapUnits_crossFrame (s c : Bool) (ps : List (ℕ × Bool)) (a b x y z : ℕ × Bool) (inner : CExpr P.R.signature) :
    wrapUnits (.comp (.tensor (.identity a) (.cup b)) (.comp (.tensor (Cat.crossRight ws s c ps) (.identity x))
      (.tensor (.identity y) (.tensor inner (.identity z))))) = wrapUnits inner :=
  wrapUnits_frame inner trivial trivial (noOccLeaves_crossRight Cat ws _ _ _) trivial trivial trivial

variable {leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} (hlp : ∀ j o a, legPiece (leg i j o a) = true)
  (hlp' : ∀ j o a, legPiece (leg' i j o a) = true)

include hlp hlp' in
theorem readoutMap_unitList (s : Bool) (k : ℕ) :
    ∀ (dd p j : ℕ) (c c' : CExpr P.R.signature), Cat.readoutMap ws leg i s k dd p j = some c →
      Cat.readoutMap ws leg' i s k dd p j = some c' → ∃ kk, Cat.readout s k = some kk ∧
        wrapUnits c = [unitAtLeg leg i (j, kk, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k))] ∧
        wrapUnits c' = [unitAtLeg leg' i (j, kk, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k))]
  | 0, _, j, c, c', hc, hc' => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hc hc'
      obtain ⟨kk, hkk, rfl⟩ := hc
      obtain ⟨kk', hkk', rfl⟩ := hc'
      rw [hkk] at hkk'
      cases hkk'
      exact ⟨kk, hkk, wrapUnits_wrapOcc Cat ws (leg i j) (hlp j) _ _ _, wrapUnits_wrapOcc Cat ws (leg' i j) (hlp' j) _ _ _⟩
  | dd + 1, p, j, c, c', hc, hc' => by
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc hc'
      obtain ⟨xz, hxz, inner, hin, rfl⟩ := hc
      obtain ⟨xz', hxz', inner', hin', rfl⟩ := hc'
      rw [hxz] at hxz'
      cases hxz'
      obtain ⟨kk, hkk, h1, h2⟩ := readoutMap_unitList s k dd xz.2 j inner inner' hin hin'
      refine ⟨kk, hkk, ?_, ?_⟩
      · rw [wrapUnits_crossFrame, h1]
      · rw [wrapUnits_crossFrame, h2]

include hlp hlp' in
mutual
/-- **The local tensors of a tree with two choices of the legs**: the same local tensors, each with its legs. -/
theorem treeMap_unitList (s : Bool) : ∀ (t : RTree) (j : ℕ) (e e' : CExpr P.R.signature × ℕ),
    Cat.treeMap ws leg i s t j = some e → Cat.treeMap ws leg' i s t j = some e' →
      ∃ L : List (ℕ × Fin P.R.signature.coupons × Word × Word), wrapUnits e.1 = L.map (unitAtLeg leg i) ∧
        wrapUnits e'.1 = L.map (unitAtLeg leg' i) ∧ ∀ x ∈ L, TreeEntry Cat s (RTree.localWords Cat s t j).1 x
  | .equality cs, j, e, e', h, h' => by
      simp only [PlusCatalogue.treeMap] at h h'
      simpa [RTree.localWords] using forestMap_unitList s cs j e e' h h'
  | .crossing _ p inv c, j, e, e', h, h' => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h h'
      obtain ⟨cj, hcj, rfl⟩ := h
      obtain ⟨cj', hcj', rfl⟩ := h'
      obtain ⟨L, h1, h2, h3⟩ := treeMap_unitList s c j cj cj' hcj hcj'
      refine ⟨L, ?_, ?_, by simpa [RTree.localWords] using h3⟩
      · simp only
        rw [wrapUnits_crossFrame, h1]
      · simp only
        rw [wrapUnits_crossFrame, h2]
  | .readout _ k p dd, j, e, e', h, h' => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h h'
      obtain ⟨c, hc, rfl⟩ := h
      obtain ⟨c', hc', rfl⟩ := h'
      obtain ⟨kk, hkk, h1, h2⟩ := readoutMap_unitList Cat ws hlp hlp' s k dd p j c c' hc hc'
      refine ⟨[(j, kk, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k))], h1, h2, ?_⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨by simp [RTree.localWords], Or.inr ⟨k, hkk, rfl⟩⟩
  | .corner _, _, _, _, h, _ => by simp [PlusCatalogue.treeMap] at h

theorem forestMap_unitList (s : Bool) : ∀ (cs : RForest) (j : ℕ) (e e' : CExpr P.R.signature × ℕ),
    Cat.forestMap ws leg i s cs j = some e → Cat.forestMap ws leg' i s cs j = some e' →
      ∃ L : List (ℕ × Fin P.R.signature.coupons × Word × Word), wrapUnits e.1 = L.map (unitAtLeg leg i) ∧
        wrapUnits e'.1 = L.map (unitAtLeg leg' i) ∧ ∀ x ∈ L, TreeEntry Cat s (RForest.localWords Cat s cs j).1 x
  | .nil, _, _, _, h, _ => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, e', h, h' => by
      simp only [PlusCatalogue.forestMap] at h h'
      simpa [RForest.localWords] using treeMap_unitList s t j e e' h h'
  | .cons t (.cons t' rest), j, e, e', h, h' => by
      simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h h'
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      obtain ⟨dup', hdup', tj', htj', rj', hrj', rfl⟩ := h'
      simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hdup hdup'
      obtain ⟨kd, hkd, rfl⟩ := hdup
      obtain ⟨kd', hkd', rfl⟩ := hdup'
      rw [hkd] at hkd'
      cases hkd'
      have hs1 := treeMap_snd Cat ws s t (j + 1) tj htj
      have hs2 := treeMap_snd Cat ws s t (j + 1) tj' htj'
      rw [hs2, ← hs1] at hrj'
      obtain ⟨Lt, a1, a2, a3⟩ := treeMap_unitList s t (j + 1) tj tj' htj htj'
      obtain ⟨Lr, b1, b2, b3⟩ := forestMap_unitList s (.cons t' rest) _ rj rj' hrj hrj'
      rw [hs1] at b3
      refine ⟨(j, kd, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]) :: (Lr ++ Lt),
        ?_, ?_, ?_⟩
      · rw [wrapUnits_comp_of_not (fun k g e => by cases e), wrapUnits_wrapOcc Cat ws (leg i j) (hlp j),
          wrapUnits_tensor, b1, a1]
        simp [unitAtLeg]
      · rw [wrapUnits_comp_of_not (fun k g e => by cases e), wrapUnits_wrapOcc Cat ws (leg' i j) (hlp' j),
          wrapUnits_tensor, b2, a2]
        simp [unitAtLeg]
      · intro x hx
        simp only [List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | hx
        · exact ⟨by simp [RForest.localWords], Or.inl ⟨hkd, rfl⟩⟩
        · exact TreeEntry.mono Cat (fun y hy => by simp [RForest.localWords, hy]) (b3 x hx)
        · exact TreeEntry.mono Cat (fun y hy => by simp [RForest.localWords, hy]) (a3 x hx)
end

end SymPlGH.Paper.Section14Record
