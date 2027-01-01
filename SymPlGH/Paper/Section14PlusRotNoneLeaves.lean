module

public import SymPlGH.Paper.Section14PlusDiscDLeaves

/-!
# The local tensors of the maps of rotated forms in the disc are inclusions and their adjoints (Lemma 14.36, with Lemma 14.43)

In the disc of the node `root` of the family with the seams, a variable whose key is that of a local tensor of a map
of a rotated form (`.rot i j none`) is a local tensor of the catalogue: the inclusion of a wire spelled as a dual
current `(N, true)` into the colour wires of a side, or the adjoint of such an inclusion (the sides and the seams,
`rotSidePieces`, `seamAt`). This is the condition `RotNoneLeaf`, carried node after node (`discRotNone_root'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **A local tensor of the catalogue at a wire spelled as a dual current**: the inclusion of the wire into the colour
wires of a side, or its adjoint. -/
def RotNoneCoupon (k : Fin P.R.signature.coupons) : Prop :=
  ∃ (s : Bool) (c : Letter) (N : ℕ), Cat.wl c = [(N, true)] ∧
    (Cat.inclusion s c = some k ∨ Cat.inclusionAdj s c = some k)

/-- **The condition at the key of a local tensor of a map of a rotated form**: the variable is a local tensor of the
catalogue at a wire spelled as a dual current. -/
def RotNoneLeaf (key : PlusVarKey) (x : CExpr P.R.signature) : Prop :=
  ∀ i j, key = .rot i j none → ∃ k, x = .occ k ∧ RotNoneCoupon Cat k

variable {Cat K r}

theorem rotNoneLeaf_of_ne {key : PlusVarKey} (x : CExpr P.R.signature) (h : ∀ i j, key ≠ .rot i j none) :
    RotNoneLeaf Cat key x :=
  fun i j e => absurd e (h i j)

theorem rotNoneLeaf_occ {i j : ℕ} {k : Fin P.R.signature.coupons} (hk : RotNoneCoupon Cat k) :
    RotNoneLeaf Cat (.rot i j none) (.occ k) :=
  fun _ _ _ => ⟨k, rfl, hk⟩

/-- **A side with the keys of its local tensors**: the inclusion and the adjoint are local tensors of the catalogue at
wires spelled as dual currents. -/
theorem side_rotNone {i tR tL j k ji ja : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2)
    (hja : 2 ≤ ja) {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT o) (s : Bool) (nports : ℕ) :
    List.Forall₂ (RotNoneLeaf Cat) (rotSideInclKeys (Record.discLeg Cat K r) i ji s nports o) (sideLeaves true o) ∧
      List.Forall₂ (RotNoneLeaf Cat) (rotSideAdjKeys (Record.discLeg Cat K r) i ja o) (sideLeaves false o) := by
  cases o with
  | none => exact ⟨.nil, .nil⟩
  | some sp =>
    obtain ⟨a, b, N, x, y, hS, hT, -, -, ha, -, -, hb, hx, hy, rfl⟩ := h
    obtain ⟨kx, hkx, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨ky, hky, rfl⟩ := Option.map_eq_some_iff.mp hy
    rw [ha]
    constructor
    · simp only [sideLeaves, ↓reduceIte, rotSideInclKeys]
      rw [leaves_wrapOcc_incl hi hji, rotOccKeys_incl hi hji]
      simp only [List.map_cons, List.map_nil]
      refine .cons ?_ (.cons ?_ .nil)
      · refine rotNoneLeaf_of_ne _ fun i' j' e => ?_
        simp only [rotInclKey] at e
        split_ifs at e <;> cases e
      · simp only [rotInclKey]
        exact rotNoneLeaf_occ ⟨_, a, N, ha, Or.inl hkx⟩
    · simp only [sideLeaves, Bool.false_eq_true, ↓reduceIte, rotSideAdjKeys]
      rw [leaves_wrapOcc_adj hi hja, rotOccKeys_adj hi hja]
      exact .cons (rotNoneLeaf_occ ⟨_, b, _, hb, Or.inr hky⟩) .nil

/-- **One seam of one side with the keys of its local tensors.** -/
theorem seamSide_rotNone {cands : Bool → List Letter} {i tR tL j k ji ja : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2) (hja : 2 ≤ ja) (s : Bool) (m : ℕ)
    (D : List (ℕ × Bool)) {o : Option (RotSide P)} {x : Option (RotSide P)}
    (h : seamSide Cat r.program (Record.discLeg Cat K r) cands i ji ja m D o = some x) :
    List.Forall₂ (RotNoneLeaf Cat) (if o.isSome then [.rot i ja none, .trans i s m, .rot i ji none] else [])
      (sideLeaves false x ++ sideLeaves true x) := by
  cases o with
  | none =>
      simp only [seamSide, Option.some.injEq] at h
      subst h
      exact .nil
  | some sp =>
      simp only [seamSide, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      unfold seamAt at hp
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
      obtain ⟨c, hc, a, ha, e, he, rfl⟩ := hp
      obtain ⟨kA, hkA, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨kI, hkI, rfl⟩ := Option.map_eq_some_iff.mp he
      have hcw := (seamWire_spec Cat hc).1.1
      simp only [sideLeaves, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
      rw [hcw, leaves_wrapOcc_adj hi hja, leaves_wrapOcc_incl hi hji]
      exact .cons (rotNoneLeaf_occ ⟨_, c, _, hcw, Or.inr hkA⟩)
        (.cons (rotNoneLeaf_of_ne _ fun _ _ e => by cases e)
          (.cons (rotNoneLeaf_occ ⟨_, c, _, hcw, Or.inl hkI⟩) .nil))

/-- **The seams with the keys of their local tensors.** -/
theorem seams_rotNone {cands : Bool → List Letter} {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    {oR oL : Option (RotSide P)} {D : List (ℕ × Bool)} :
    ∀ (m n : ℕ) {ss : List (Option (RotSide P) × Option (RotSide P))},
      seamsOf Cat r.program (Record.discLeg Cat K r) cands i oR oL D m n = some ss →
        List.Forall₂ (RotNoneLeaf Cat)
          (((List.range n).map (· + m)).flatMap fun m' =>
            (if oL.isSome then seamKeys i false m' (seamCtrA false m') (seamCtrI false m') else []) ++
              (if oR.isSome then seamKeys i true m' (seamCtrA true m') (seamCtrI true m') else []))
          (seamsLeavesS ss)
  | _, 0, ss, h => by
      simp only [seamsOf, Option.some.injEq] at h
      subst h
      exact .nil
  | m, n + 1, ss, h => by
      simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨pR, hR, pL, hL, ss', hss', rfl⟩ := h
      have ih := seams_rotNone hi (m + 1) n hss'
      have e : ((List.range (n + 1)).map (· + m)) = m :: ((List.range n).map (· + (m + 1))) := by
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map]
        congr 1
        · omega
        · refine List.map_congr_left fun x _ => ?_
          simp only [Function.comp_apply]
          omega
      rw [e, List.flatMap_cons]
      simp only [seamsLeavesS, List.flatMap_cons] at ih ⊢
      have sL := seamSide_rotNone hi (by decide : (1 : ℕ) < 2) (by decide : 2 ≤ 2) false m D hL
      have sR := seamSide_rotNone hi (by decide : (0 : ℕ) < 2) (by decide : 2 ≤ 3) true m D hR
      have eL : (if oL.isSome then seamKeys i false m (seamCtrA false m) (seamCtrI false m) else []) =
          (if oL.isSome then [.rot i 2 none, .trans i false m, .rot i 1 none] else []) := rfl
      have eR : (if oR.isSome then seamKeys i true m (seamCtrA true m) (seamCtrI true m) else []) =
          (if oR.isSome then [.rot i 3 none, .trans i true m, .rot i 0 none] else []) := rfl
      rw [eL, eR]
      have := List.rel_append (List.rel_append sL sR) ih
      simpa only [List.append_assoc] using this

variable (Cat K r) in
/-- **The local tensors of the disc of the map of a rotated form with the seams are inclusions and their adjoints**,
the condition passing from the keys of the disc of the map of the form. -/
theorem rotDiscKeysS_rotNone (cands : Bool → List Letter) (i tR tL j k : ℕ)
    (Δj Δ : Disc Letter (Section14Composite.Piece P)) (ksJ : List PlusVarKey)
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hJ : List.Forall₂ (RotNoneLeaf Cat) ksJ (plusVarLeaves (flatten Cat r.program (Δj.term (plusKinds Cat r.program)))))
    (hΔ : rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some Δj) i tR tL j k = some Δ) :
    List.Forall₂ (RotNoneLeaf Cat)
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI i tR tL j k ksJ)
      (plusVarLeaves (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))) := by
  unfold rotMapDisc' at hΔ
  unfold rotDiscKeysS
  split at hΔ
  · rename_i dJ' lR lL lJ e1 e2 e3 e4
    cases e1
    rw [e2, e3, e4]
    split at hΔ
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      simp only [f1, f2, f3, f4, f5]
      split_ifs at hΔ with hn
      split at hΔ
      · rename_i oR oL g1 g2
        obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp hΔ
        simp only [hn, ↓reduceIte, g1, g2]
        have hRs := rotSidePieces_spec Cat _ _ g1
        have hLs := rotSidePieces_spec Cat _ _ g2
        have sR := side_rotNone hi (by decide : (0 : ℕ) < 2) (by decide : 2 ≤ 3) hRs true
          (Cat.ports r.program cJ.1).length
        have sL := side_rotNone hi (by decide : (1 : ℕ) < 2) (by decide : 2 ≤ 2) hLs false
          (Cat.ports r.program cJ.1).length
        have hlen := (seamsOf_specS 1 _ hss).1
        have hpos : 0 < (rotPorts Cat r.program cJ.1).length := by
          unfold rotPorts
          cases h : dualPorts (Cat.ports r.program cJ.1) <;> simp
        have sS := seams_rotNone hi 1 _ hss
        rw [← seamOrder_keysS] at sS
        rw [leaves_rotDiscS Cat r.program oR oL ss cJ.1 cJ.2 Δj (by omega)]
        exact List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append sR.1
          sL.1) sS) sL.2) sR.2) hJ
      · cases hΔ
    · cases hΔ
  · cases hΔ

/-- **The variables of the disc of the node `root` of the family with the seams with the key of a local tensor of a
map of a rotated form are inclusions and their adjoints** at wires spelled as dual currents. -/
theorem discRotNone_root' (cands : Bool → List Letter) (root : ℕ) (Δ : Disc Letter (Section14Composite.Piece P))
    (hΔ : Record.discAt' Cat (Record.discLeg Cat K r) cands K r root = some Δ) :
    List.Forall₂ (RotNoneLeaf Cat)
      (Record.discKeys' Cat K cands r
        (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) root)
      (plusVarLeaves (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))) :=
  discRel_root (Record.gapPlan Cat K r) (rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K))
    (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI)
    (fun key x _ ha => rotNoneLeaf_of_ne x fun i j e => by subst e; exact ha)
    (fun i tR tL j k => by unfold rotMapDisc'; rfl)
    (fun i tR tL j k Δj Δ ksJ hi hJ hΔ => rotDiscKeysS_rotNone Cat K r cands i tR tL j k Δj Δ ksJ hi hJ hΔ)
    root Δ hΔ

end SymPlGH.Paper.Section14Record
