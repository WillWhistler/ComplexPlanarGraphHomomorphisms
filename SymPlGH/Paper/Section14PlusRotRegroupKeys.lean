module

public import SymPlGH.Paper.Section14PlusRotRegroupFinal

/-!
# The keys of the regrouping (proof of Lemma 14.36, with Lemma 14.43)

The seams of the disc of the map of a rotated form (`seamsOf`) are one per gap between two ports, present exactly on
the sides that are maps (`seamsOf_length_sides`). So the keys of the seams in the order of the disc (`wrapsK`: at each gap the
left side, then the right side) are those of `seamOrder` (`wrapsK_eq_seamOrder`), and the keys of the seams of one side
in the order of its chain (`sideChainK`) are those of `rotChainKeys` (`sideChainK_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The seams are one per gap, present exactly on the sides that are maps.** -/
theorem seamsOf_length_sides (i : ℕ) (oR oL : Option (RotSide P)) (D : List (ℕ × Bool)) :
    ∀ (k m : ℕ) (ss : List (Option (RotSide P) × Option (RotSide P))),
      seamsOf Cat ws leg cands i oR oL D m k = some ss →
        ss.length = k ∧ ∀ x ∈ ss, (x.1 = none ↔ oR = none) ∧ (x.2 = none ↔ oL = none)
  | 0, m, ss, h => by
      simp only [seamsOf, Option.some.injEq] at h
      subst h
      simp
  | k + 1, m, ss, h => by
      simp only [seamsOf] at h
      rcases hR : seamSide Cat ws leg cands i 0 3 m D oR with _ | sR
      · rw [hR] at h; simp at h
      rcases hL : seamSide Cat ws leg cands i 1 2 m D oL with _ | sL
      · rw [hR, hL] at h; simp at h
      rcases hS : seamsOf Cat ws leg cands i oR oL D (m + 1) k with _ | ss'
      · rw [hR, hL, hS] at h; simp at h
      rw [hR, hL, hS] at h
      simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hlen, hall⟩ := seamsOf_length_sides i oR oL D k (m + 1) ss' hS
      have eR : (sR = none ↔ oR = none) := by
        rcases oR with _ | r
        · simp only [seamSide, Option.some.injEq] at hR; simp [hR]
        · simp only [seamSide] at hR
          obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hR
          simp
      have eL : (sL = none ↔ oL = none) := by
        rcases oL with _ | l
        · simp only [seamSide, Option.some.injEq] at hL; simp [hL]
        · simp only [seamSide] at hL
          obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hL
          simp
      refine ⟨by simp [hlen], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨eR, eL⟩
      · exact hall x hx

/-- The key of the adjoint of the inclusion at the seam `m` of the side `s`. -/
def seamKA (i : ℕ) (jA : Bool → ℕ → ℕ) (s : Bool) (m : ℕ) : List PlusVarKey := [.rot i (jA s m) none]

/-- The keys of the reader and of the inclusion at the seam `m` of the side `s`. -/
def seamKI (i : ℕ) (jI : Bool → ℕ → ℕ) (s : Bool) (m : ℕ) : List PlusVarKey := [.trans i s m, .rot i (jI s m) none]

theorem seamKeys_eq (i : ℕ) (jA jI : Bool → ℕ → ℕ) (s : Bool) (m : ℕ) :
    seamKeys i s m (jA s m) (jI s m) = seamKA i jA s m ++ seamKI i jI s m := rfl

theorem filter_range_ne_zero : ∀ n : ℕ, (List.range n).filter (· ≠ 0) = List.range' 1 (n - 1)
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.filter_append, filter_range_ne_zero n]
      rcases n with _ | n
      · rfl
      · simp [List.range'_concat]; omega

theorem sideSeamK_seam (i : ℕ) (jA jI : Bool → ℕ → ℕ) (b : Bool) (m : ℕ) (x o : Option (RotSide P))
    (hx : x = none ↔ o = none) :
    sideSeamK (seamKA i jA b m) (seamKI i jI b m) x =
      (if o.isSome then [(b, m)] else []).flatMap (fun sm => seamKeys i sm.1 sm.2 (jA sm.1 sm.2) (jI sm.1 sm.2)) := by
  rcases x with _ | sx <;> rcases o with _ | so <;> simp_all [sideSeamK, seamKeys_eq]

/-- **The keys of the seams in the order of the disc are those of `seamOrder`.** -/
theorem wrapsK_eq (i : ℕ) (jA jI : Bool → ℕ → ℕ) (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ), Q ≠ [] →
      ss.length = Q.length - 1 → (∀ x ∈ ss, (x.1 = none ↔ oR = none) ∧ (x.2 = none ↔ oL = none)) →
      wrapsK (seamKA i jA true) (seamKI i jI true) (seamKA i jA false) (seamKI i jI false) ss Q m =
        ((List.range' m (Q.length - 1)).flatMap fun m' =>
          (if oL.isSome then [(false, m')] else []) ++ (if oR.isSome then [(true, m')] else [])).flatMap
            (fun sm => seamKeys i sm.1 sm.2 (jA sm.1 sm.2) (jI sm.1 sm.2))
  | _, [], _, h, _, _ => absurd rfl h
  | ss, [_], m, _, _, _ => by simp [wrapsK]
  | ss, q :: q' :: rest, m, _, hlen, hall => by
      obtain ⟨s, ss', rfl⟩ : ∃ s ss', ss = s :: ss' := by
        cases ss with
        | nil => simp at hlen
        | cons s ss' => exact ⟨s, ss', rfl⟩
      have hs := hall s (by simp)
      have ih := wrapsK_eq i jA jI oR oL ss' (q' :: rest) (m + 1) (List.cons_ne_nil _ _)
        (by simp at hlen ⊢; omega) (fun x hx => hall x (by simp [hx]))
      have e : (q :: q' :: rest).length - 1 = (q' :: rest).length - 1 + 1 := by simp
      simp only [wrapsK, List.headD_cons, List.tail_cons]
      rw [ih, e, List.range'_succ, List.flatMap_cons, List.flatMap_append, List.flatMap_append,
        sideSeamK_seam i jA jI false m s.2 oL hs.2, sideSeamK_seam i jA jI true m s.1 oR hs.1]

/-- **The keys of the seams of one side in the order of its chain.** -/
theorem sideChainK_eq (i : ℕ) (jA jI : Bool → ℕ → ℕ) (b : Bool) (o : Option (RotSide P))
    (f : Option (RotSide P) × Option (RotSide P) → Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ), Q ≠ [] →
      ss.length = Q.length - 1 → (∀ x ∈ ss, (f x = none ↔ o = none)) →
      sideChainK (seamKA i jA b) (seamKI i jI b) (ss.map f) Q m =
        (if o.isSome then ((List.range' m (Q.length - 1)).flatMap fun m' => seamKeys i b m' (jA b m') (jI b m'))
          else [])
  | _, [], _, h, _, _ => absurd rfl h
  | ss, [_], m, _, _, _ => by simp [sideChainK]
  | ss, q :: q' :: rest, m, _, hlen, hall => by
      obtain ⟨s, ss', rfl⟩ : ∃ s ss', ss = s :: ss' := by
        cases ss with
        | nil => simp at hlen
        | cons s ss' => exact ⟨s, ss', rfl⟩
      have hs := hall s (by simp)
      have ih := sideChainK_eq i jA jI b o f ss' (q' :: rest) (m + 1) (List.cons_ne_nil _ _)
        (by simp at hlen ⊢; omega) (fun x hx => hall x (by simp [hx]))
      have e : (q :: q' :: rest).length - 1 = (q' :: rest).length - 1 + 1 := by simp
      simp only [List.map_cons, sideChainK, List.headD_cons, List.tail_cons]
      rw [ih, e, List.range'_succ, List.flatMap_cons, sideSeamK_seam i jA jI b m (f s) o hs]
      rcases o with _ | so <;> simp [List.flatMap_cons]

section Wrapper

variable {d : ℕ}

/-- **The conditions of the regrouping at the map of a rotated form** `.rotMap tR tL j k` at the node `i`: for the data
of the pieces, at every choice of the legs, the items, the sides and the seams that define the disc with the seams,
the conditions `RotRegroupHyps` with the keys of the disc (the seams keyed by `seamKA`, `seamKI`). -/
def RotRegroupConds (Dt : PTData P.R.signature d) (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (jA jI : Bool → ℕ → ℕ) (i tR tL j k : ℕ) : Prop :=
  ∀ (dimE : ℕ → ℕ), PieceHyps Cat ws dimE → CrossAppendLaw Cat dimE (OldWord Cat) → (∀ s, (Cat.colour s).2 = false) →
  (∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
    Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
      Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e') →
  ∀ (dJ : Disc Letter (Piece P)) (dk : List PlusVarKey) (lR lL lJ cJ cR cL cLt cRt : List Item × List Item)
    (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))),
    (∀ E ps, CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (dJ.term (plusKinds Cat ws))) = some (E, ps) →
      dk.length = ps.length) →
    legs tR = some lR → legs tL = some lL → legs j = some lJ → splitItems ws k lJ.2 = some cJ →
    splitItems ws ((itemsWord ws lR.1).length - k) lR.1 = some cR →
    splitItems ws ((itemsWord ws lL.1).length - k) lL.1 = some cL → splitItems ws k lL.2 = some cLt →
    splitItems ws k lR.2 = some cRt → cJ.1.all (itemIsNode ws) = true →
    rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
      (itemsWord ws cRt.2) = some oR →
    rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
      (itemsWord ws cLt.2) = some oL →
    seamsOf Cat ws leg cands i oR oL (rotPorts Cat ws cJ.1) 1 ((rotPorts Cat ws cJ.1).length - 1) = some ss →
    RotRegroupHyps Cat ws Dt oR oL ss cJ.1 cJ.2 cR cL cLt dJ
      (rotSideInclKeys leg i 0 true (Cat.ports ws cJ.1).length oR) (rotSideInclKeys leg i 1 false (Cat.ports ws cJ.1).length oL)
      (rotSideAdjKeys leg i 2 oL) (rotSideAdjKeys leg i 3 oR) dk (seamKA i jA true) (seamKI i jI true)
      (seamKA i jA false) (seamKI i jI false)

theorem optK_inclKeys (i j : ℕ) (s : Bool) (n : ℕ) (o : Option (RotSide P)) :
    optK (rotSideInclKeys leg i j s n o) o = rotSideInclKeys leg i j s n o := by
  cases o <;> rfl

theorem optK_adjKeys (i j : ℕ) (o : Option (RotSide P)) : optK (rotSideAdjKeys leg i j o) o = rotSideAdjKeys leg i j o := by
  cases o <;> rfl

/-- **The regrouping** (Lemma 14.43, the disc of the map of a form): under its conditions. -/
theorem rotRegroup_of_conds (Dt : PTData P.R.signature d) (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (jA jI : Bool → ℕ → ℕ) (i tR tL j k : ℕ) (h : RotRegroupConds Cat ws leg cands Dt K legs jA jI i tR tL j k) :
    RotRegroup Cat ws leg cands Dt K legs jA jI i tR tL j k := by
  intro dimE hPH hCA hcol hval dJ dk Δ' c hdk hΔ hc ρ α
  rcases hlR : legs tR with _ | lR
  · simp [rotMapDisc', hlR] at hΔ
  rcases hlL : legs tL with _ | lL
  · simp [rotMapDisc', hlR, hlL] at hΔ
  rcases hlJ : legs j with _ | lJ
  · simp [rotMapDisc', hlR, hlL, hlJ] at hΔ
  rcases hcJ : splitItems ws k lJ.2 with _ | cJ
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ] at hΔ
  rcases hcR : splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with _ | cR
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR] at hΔ
  rcases hcL : splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with _ | cL
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL] at hΔ
  rcases hcLt : splitItems ws k lL.2 with _ | cLt
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt] at hΔ
  rcases hcRt : splitItems ws k lR.2 with _ | cRt
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt] at hΔ
  by_cases hall : cJ.1.all (itemIsNode ws) = true
  swap
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall] at hΔ
  rcases hoR : rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
      (itemsWord ws cR.1) (itemsWord ws cRt.2) with _ | oR
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR] at hΔ
  rcases hoL : rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1)))
      (itemsWord ws cL.1) (itemsWord ws cLt.2) with _ | oL
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR, hoL] at hΔ
  rcases hss : seamsOf Cat ws leg cands i oR oL (rotPorts Cat ws cJ.1) 1 ((rotPorts Cat ws cJ.1).length - 1) with _ | ss
  · simp [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR, hoL, hss] at hΔ
  simp only [rotMapDisc', hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR, hoL, hss, if_true, Option.map_some,
    Option.some.injEq] at hΔ
  simp only [rotMapRegrouped, hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR, hoL, hss, if_true, Option.map_some,
    Option.some.injEq] at hc
  subst hΔ hc
  simp only [rotDiscKeysS, rotRegroupedKeys, hlR, hlL, hlJ, hcJ, hcR, hcL, hcLt, hcRt, hall, hoR, hoL, if_true]
  have H := h dimE hPH hCA hcol hval dJ dk lR lL lJ cJ cR cL cLt cRt oR oL ss hdk hlR hlL hlJ hcJ hcR hcL hcLt hcRt hall
    hoR hoL hss
  have D := deq_rotDisc_regrouped Cat ws Dt oR oL ss cJ.1 cJ.2 cR cL cLt dJ _ _ _ _ dk _ _ _ _ H ρ α
  obtain ⟨hlen, hcons⟩ := seamsOf_length_sides Cat ws leg cands i oR oL (rotPorts Cat ws cJ.1) _ 1 ss hss
  have hQne := rotPorts_ne_nil Cat ws cJ.1
  rw [optK_inclKeys, optK_inclKeys, optK_adjKeys, optK_adjKeys,
    wrapsK_eq i jA jI oR oL ss _ 1 hQne hlen hcons,
    sideChainK_eq i jA jI false oL Prod.snd ss _ 1 hQne hlen (fun x hx => (hcons x hx).2),
    sideChainK_eq i jA jI true oR Prod.fst ss _ 1 hQne hlen (fun x hx => (hcons x hx).1)] at D
  convert D using 2
  · simp only [seamOrder, filter_range_ne_zero, List.flatMap_append, List.append_assoc]
  · rcases oR with _ | sR <;> rcases oL with _ | sL <;>
      simp only [rotChainKeys, filter_range_ne_zero, rotSideInclKeys, rotSideAdjKeys, Option.isSome_none,
        Option.isSome_some, if_true, if_false, Bool.false_eq_true, List.nil_append, List.append_nil, List.append_assoc]

end Wrapper

end SymPlGH.Paper.Section14Composite
