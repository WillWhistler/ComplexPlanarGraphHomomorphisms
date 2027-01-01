module

public import SymPlGH.Paper.Section14PlusCapSafePairs

/-!
# Pairings in detached trees and rotated forms

An unwrapped readout has no pairing: its colour cap lies inside its local tensor. A rotation
pairs only the dual word of the ports of the selected program nodes.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Q : Letter → Prop)

theorem safePairs_crossWraps (s : Bool) :
    ∀ (rs : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)), Disc.SafePairs (plusKinds Cat ws) Q Δ →
      Disc.SafePairs (plusKinds Cat ws) Q (crossWraps Cat ws s rs Δ)
  | [], _, hΔ => hΔ
  | _ :: rs, Δ, hΔ => safePairs_crossWraps s rs Δ hΔ

/-- A listed readout without absorbed crossings has no pairing: its colour cap is inside its local tensor. -/
theorem safePairs_readDisc0 (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) :
    Disc.SafePairs (plusKinds Cat ws) Q (readDisc0 Cat ws s k p e) := by
  simp [readDisc0, Disc.SafePairs, Body.SafePairs]

theorem safePairs_detRead (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ) (Δ : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some Δ →
      Disc.SafePairs (plusKinds Cat ws) Q Δ
  | 0, p, j, G, Δ, hΔ => by
      simp only [detRead, Option.map_eq_some_iff] at hΔ
      obtain ⟨e, -, rfl⟩ := hΔ
      exact safePairs_readDisc0 Cat ws Q s k p e
  | d + 1, p, j, G, Δ, hΔ => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨xz, -, D', hD', rfl⟩ := hΔ
      exact safePairs_crossWraps Cat ws Q s _ _ (safePairs_detRead leg i s k d xz.2 j _ D' hD')

mutual
/-- All pairings in a detached subtree are the readout caps. -/
theorem safePairs_detTree (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (Δ : Disc Letter (Piece P)) (j' : ℕ),
      detTree Cat ws leg i s t j G = some (Δ, j') → Disc.SafePairs (plusKinds Cat ws) Q Δ
  | .equality cs, j, G, Δ, j', hΔ => by
      simp only [detTree] at hΔ
      exact safePairs_detForest leg i s cs j G Δ j' hΔ
  | .crossing _ p inv c, j, G, Δ, j', hΔ => by
      simp only [detTree, Option.map_eq_some_iff] at hΔ
      obtain ⟨dc, hdc, hdd⟩ := hΔ
      obtain ⟨rfl, -⟩ := Prod.mk.inj hdd
      exact safePairs_crossWraps Cat ws Q s _ _ (safePairs_detTree leg i s c j _ dc.1 dc.2 hdc)
  | .readout _ k p d, j, G, Δ, j', hΔ => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hΔ
      obtain ⟨D', hD', rfl, -⟩ := hΔ
      exact safePairs_detRead Cat ws Q leg i s k d p j G D' hD'
  | .corner _, j, G, Δ, j', hΔ => by simp [detTree] at hΔ

theorem safePairs_detForest (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (Δ : Disc Letter (Piece P)) (j' : ℕ),
      detForest Cat ws leg i s cs j G = some (Δ, j') → Disc.SafePairs (plusKinds Cat ws) Q Δ
  | .nil, j, G, Δ, j', hΔ => by simp [detForest] at hΔ
  | .cons t .nil, j, G, Δ, j', hΔ => by
      simp only [detForest] at hΔ
      exact safePairs_detTree leg i s t j G Δ j' hΔ
  | .cons t (.cons t' rest), j, G, Δ, j', hΔ => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
      obtain ⟨dup, -, tj, htj, rj, hrj, hDD⟩ := hΔ
      obtain ⟨rfl, -⟩ := Prod.mk.inj hDD
      exact ⟨safePairs_detForest leg i s (.cons t' rest) tj.2 G rj.1 rj.2 hrj,
        safePairs_detTree leg i s t (j + 1) _ tj.1 tj.2 htj, trivial⟩
end

/-- Detached trees satisfy the pairing condition for every predicate on auxiliary wires. -/
theorem safePairs_detached (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) {m : Letter}
    {t : RTree} {G : List ℕ} {Δ : Disc Letter (Piece P)} (hΔ : detachedDisc Cat ws leg i m t G = some Δ) :
    Disc.SafePairs (plusKinds Cat ws) Q Δ := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := hΔ
  exact ⟨safePairs_detTree Cat ws Q leg i _ t 2 G dt.1 dt.2 hdt, trivial⟩

theorem safePairs_layer {p : Word} {t : Term Letter (Piece P)} {Δ : Disc Letter (Piece P)}
    (h : Disc.SafePairs (plusKinds Cat ws) Q Δ) :
    Disc.SafePairs (plusKinds Cat ws) Q (.local p (some t) (.disc Δ .nil)) :=
  ⟨h, trivial⟩

theorem safePairs_rotWraps (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (h : Disc.SafePairs (plusKinds Cat ws) Q Δ) :
    ∀ L, Disc.SafePairs (plusKinds Cat ws) Q (rotWraps Cat ws oR oL L Δ)
  | [] => h
  | _ :: L => safePairs_rotWraps oR oL Δ h L

/-- A rotation adds one pairing, on the dual of its initial port word. -/
theorem safePairs_rotDisc (oR oL : Option (RotSide P)) (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P))
    (hJ : Disc.SafePairs (plusKinds Cat ws) Q dJ)
    (hQ : ∀ a ∈ WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)), Q a) :
    Disc.SafePairs (plusKinds Cat ws) Q (rotDisc Cat ws oR oL c₁ c₂ dJ) := by
  unfold rotDisc
  refine ⟨?_, Or.inl hQ⟩
  have hR : Disc.SafePairs (plusKinds Cat ws) Q (adjR Cat oR oL dJ) := by
    cases oR with
    | none => exact hJ
    | some sp => exact safePairs_layer Cat ws Q hJ
  have hL : Disc.SafePairs (plusKinds Cat ws) Q (adjL Cat oR oL (adjR Cat oR oL dJ)) := by
    cases oL with
    | none => exact hR
    | some sp => exact safePairs_layer Cat ws Q hR
  have hW := safePairs_rotWraps Cat ws Q oR oL _ hL (rotPorts Cat ws c₁)
  have hIL : Disc.SafePairs (plusKinds Cat ws) Q (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ)))) := by
    cases oL with
    | none => exact hW
    | some sp => exact safePairs_layer Cat ws Q hW
  cases oR with
  | none => exact hIL
  | some sp => exact safePairs_layer Cat ws Q hIL

/-- The node test in the construction of a rotated map supplies the hypothesis on its paired word. -/
theorem rotMap_safePairs {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
    {legs : ℕ → Option (List Item × List Item)} {dJ : Option (Disc Letter (Piece P))} {i tR tL j k : ℕ}
    {Δ : Disc Letter (Piece P)}
    (hQ : ∀ c : List Item, c.all (itemIsNode ws) = true →
      ∀ a ∈ WordNode.dualWord (Cat.pws ws (Cat.ports ws c)), Q a)
    (hΔ : rotMapDisc Cat ws leg K legs dJ i tR tL j k = some Δ)
    (hJ : ∀ Δ', dJ = some Δ' → Disc.SafePairs (plusKinds Cat ws) Q Δ') :
    Disc.SafePairs (plusKinds Cat ws) Q Δ := by
  obtain ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, rfl, -, -, -, -, -, -, -, -, hn, -, -, rfl⟩ :=
    rotMapDisc_eq_some Cat ws leg hΔ
  exact safePairs_rotDisc Cat ws Q oR oL cJ.1 cJ.2 dJ' (hJ dJ' rfl) (hQ cJ.1 hn)

end SymPlGH.Paper.Section14Composite
