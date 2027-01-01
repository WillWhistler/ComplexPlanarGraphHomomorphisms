module

public import SymPlGH.Paper.Section14PlusSideChainKeys

/-!
# The pieces of a side and of its seams (proof of Lemma 14.36, with Lemma 14.43)

* `sideSpec_pieces`: a side that is a map `β` (`SideSpec`) has an inclusion and an adjoint that are local tensors with
  their legs (`occPiece`) of a wire spelled `(N, true)` and of a wire spelled `(M, true)`;
* `seamAt_pieces`: the inclusion and the adjoint at a seam are local tensors with their legs of a wire spelled
  `(K, true)`;
* `seamsOf_seamsOK`: the seams of a side (`seamsOf`) are the pieces at the currents transported past the later ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem occAt_some {i j : ℕ} {k : Option (Fin P.R.signature.coupons)} {u v : Word} {x : CExpr P.R.signature}
    (h : Cat.occAt ws leg i j k u v = some x) : ∃ k', k = some k' ∧ x = Cat.wrapOcc ws (leg i j) k' u v := by
  unfold PlusCatalogue.occAt at h
  obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨k', hk, rfl⟩

theorem sideSpec_pieces {K : RecordKit} {i ji ja : ℕ} {Yf uS uT : Word} {sp : RotSide P}
    (h : SideSpec Cat ws leg K i ji ja Yf uS uT (some sp)) :
    ∃ (a b : Letter) (kI kA : Fin P.R.signature.coupons), Cat.inclusion sp.side a = some kI ∧
      Cat.inclusionAdj sp.side b = some kA ∧
      sp.incl = occPiece Cat ws leg i ji kI (Cat.wl a) (colourPair Cat sp.side) ∧
      sp.adj = occPiece Cat ws leg i ja kA (colourPair Cat sp.side) (Cat.wl b) := by
  obtain ⟨a, b, N, x, y, -, -, -, -, -, -, -, -, hx, hy, rfl⟩ := h
  obtain ⟨kI, hkI, rfl⟩ := occAt_some Cat ws leg hx
  obtain ⟨kA, hkA, rfl⟩ := occAt_some Cat ws leg hy
  exact ⟨a, b, kI, kA, hkI, hkA, rfl, rfl⟩

theorem seamAt_pieces {cands : Bool → List Letter} {i ji ja : ℕ} {s : Bool} {K : ℕ} {p : RotSide P}
    (h : seamAt Cat ws leg cands i ji ja s K = some p) :
    p.side = s ∧ SeamPieces Cat ws leg i ji ja s K p := by
  unfold seamAt at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, a, ha, e, he, rfl⟩ := h
  obtain ⟨⟨hw, -, -⟩, -⟩ := seamWire_spec Cat hc
  obtain ⟨kA, hkA, rfl⟩ := occAt_some Cat ws leg ha
  obtain ⟨kI, hkI, rfl⟩ := occAt_some Cat ws leg he
  exact ⟨rfl, c, kI, kA, hw, hkI, hkA, rfl, rfl⟩

theorem seamsOf_seamsOK {cands : Bool → List Letter} {i : ℕ} (isR : Bool) (sp : RotSide P) (oO : Option (RotSide P))
    (D : List (ℕ × Bool)) :
    ∀ (k m : ℕ) (sp' : List (Option (RotSide P) × Option (RotSide P))) (Ds : List (ℕ × Bool)),
      seamsOf Cat ws leg cands i (if isR then some sp else oO) (if isR then oO else some sp) D m k = some sp' →
      Ds.length = k + 1 → Ds.drop 1 = D.drop m →
      SeamsOK Cat ws leg i (if isR then 0 else 1) (if isR then 3 else 2) sp.side
        (sp'.map (if isR then Prod.fst else Prod.snd)) Ds (sideCur sp)
  | 0, m, sp', Ds, h, hl, _ => by
      rcases Ds with _ | ⟨q, _ | ⟨q', L⟩⟩
      · simp at hl
      · simp [SeamsOK]
      · simp at hl
  | k + 1, m, sp', Ds, h, hl, hD => by
      rcases Ds with _ | ⟨q, _ | ⟨q', L⟩⟩
      · simp at hl
      · simp at hl
      simp only [List.drop_one, List.tail_cons] at hD
      have hD' : (q' :: L).drop 1 = D.drop (m + 1) := by
        rw [← List.drop_drop, ← hD]
      simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨sR, hR, sL, hL, rest, hrest, rfl⟩ := h
      have ih := seamsOf_seamsOK isR sp oO D k (m + 1) rest (q' :: L) hrest (by simpa using hl) hD'
      cases isR
      · simp only [seamSide, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hL
        obtain ⟨p, hp, rfl⟩ := hL
        rw [← hD] at hp
        exact ⟨(seamAt_pieces Cat ws leg hp).2, ih⟩
      · simp only [seamSide, ↓reduceIte, Option.map_eq_some_iff] at hR
        obtain ⟨p, hp, rfl⟩ := hR
        rw [← hD] at hp
        exact ⟨(seamAt_pieces Cat ws leg hp).2, ih⟩


end SymPlGH.Paper.Section14Composite
