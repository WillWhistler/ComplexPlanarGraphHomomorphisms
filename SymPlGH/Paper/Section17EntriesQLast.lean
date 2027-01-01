module

public import SymPlGH.Paper.Section17EntriesQData

/-!
# Lemma 17.27 for Clifford summands: the closed diagram of the last test

The decorated closed expression of all the groups, with the labels inserted, is the closed diagram of Lemma
17.27. At an outer face label `x` every labelled atom carries the face labels propagated from `x` along its label
references (`qPathAt`); its local matrix there (`qRefMat`) is its block at these face labels when they pass the atom
(`qRefMat_of_law`), zero otherwise (`qRefMat_of_law_none`), and the padded blocks are read through the frames of the
embedding of the coordinates of type Q (`padBlk_frame_map`). The entry at `x` is the value of the closed expression with
these local matrices (`lvalB_lastTest_value`). The Q value of the template of the last test at `x` is the phase sum of
its bit data times the arc program on its instantiated codes (`qValueL_lastTest_arcs`), and the arc program computes
the value of the closed strand program when the coded atoms are in ribbon form with homogeneous moves
(`strandValueProgram_qLayerEntries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Ordinary SymPlGH.Complexity.Structured
open Matrix

section Layers

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {m : ℕ} {E : Type} (shiftE : ℕ → E → E) (atomQ : A → List (E × Bool)) (inst : E → MoveCode m)
  (codeLetter : Fin m → Fin 4 → Fin m) (s : Fin n → ℕ)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)

set_option backward.isDefEq.respectTransparency false in
/-- **The arc program on the instantiated codes of the layers of a closed expression computes the value of the closed
strand program**, at every list of codes, when the coded atoms are in ribbon form (`hR`) with homogeneous moves
(`hH`). -/
theorem strandValueProgram_qLayerEntries (hcomp : ∀ a b x, shiftE a (shiftE b x) = shiftE (a + b) x)
    (hshift : ∀ k x, inst (shiftE k x) = shiftCode k (inst x)) (cs : List (Fin 4))
    (Mc : ∀ aw : A × ZMod 4, Matrix (WordIdx (strandDim (d := sd) s) (out aw.1))
      (WordIdx (strandDim (d := sd) s) (inp aw.1)) L.K)
    (hR : AtomForm par s Mc (qAtomProg atomQ inst codeLetter Tab))
    (hH : ∀ a (c : Fin 4), ∀ tb ∈ atomQ a,
      MoveHomog par (codeMove Tab (qCodeInst inst codeLetter [c] (tb.1, (tb.2, 0)))))
    (e : PExpr A inp out [] []) :
    (strandValueProgram L par Tab).run
        ((qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map (qCodeInst inst codeLetter cs)) =
      Strand.value par
        ((((qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map (qCodeInst inst codeLetter cs)).map
          MoveCode.decode).map fun μ => μ.1.toMove Tab) := by
  have hf := qLayerEntries_flatten shiftE atomQ inst codeLetter Tab s hcomp hshift cs e 0
  simp only [Nat.zero_add] at hf
  have e1 : ((((qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map (qCodeInst inst codeLetter cs)).map
      MoveCode.decode).map fun μ => μ.1.toMove Tab) =
      (qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map
        (fun q => (codeMove Tab (qCodeInst inst codeLetter cs q)).1) := by
    simp only [List.map_map]
    rfl
  obtain ⟨h1, h2, -⟩ := PExpr.flatten_spec par hR
    (PExpr.retag e fun k => ((cs.getD (PExpr.occEquiv e k) 0 : Fin 4) : ZMod 4))
  exact TypedRecord.strandValue_of_valid L par Tab _ (by rw [e1, hf]; exact h1) (by rw [e1, hf]; exact h2) (fun μ hμ => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hμ
    obtain ⟨l, -, tb, htb, i, rfl⟩ := mem_qLayerEntries shiftE atomQ _ 0 q hq
    change MoveHomog par (codeMove Tab (qCodeInst inst codeLetter cs (shiftE l.1 tb.1, (tb.2, i))))
    rw [qCodeInst_shift shiftE inst codeLetter hshift cs l.1 (tb.1, (tb.2, i)), codeMove_shiftCode_pair,
      TypedRecord.moveHomog_shiftMove L par, qCodeInst_index]
    exact hH _ _ tb htb)

set_option backward.isDefEq.respectTransparency false in
/-- **The closed strand program of the instantiated codes of the layers of a closed expression is valid**: it acts on
the empty row and ends on it, and its moves are homogeneous, when the coded atoms are in ribbon form with homogeneous
moves. -/
theorem qLayerEntries_valid (hcomp : ∀ a b x, shiftE a (shiftE b x) = shiftE (a + b) x)
    (hshift : ∀ k x, inst (shiftE k x) = shiftCode k (inst x)) (cs : List (Fin 4))
    (Mc : ∀ aw : A × ZMod 4, Matrix (WordIdx (strandDim (d := sd) s) (out aw.1))
      (WordIdx (strandDim (d := sd) s) (inp aw.1)) L.K)
    (hR : AtomForm par s Mc (qAtomProg atomQ inst codeLetter Tab))
    (hH : ∀ a (c : Fin 4), ∀ tb ∈ atomQ a,
      MoveHomog par (codeMove Tab (qCodeInst inst codeLetter [c] (tb.1, (tb.2, 0)))))
    (e : PExpr A inp out [] []) :
    InRange ((((qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map (qCodeInst inst codeLetter cs)).map
        MoveCode.decode).map fun μ => μ.1.toMove Tab) 0 ∧
      widthOut ((((qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map (qCodeInst inst codeLetter cs)).map
        MoveCode.decode).map fun μ => μ.1.toMove Tab) 0 = 0 ∧
      ∀ μ ∈ (qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map (qCodeInst inst codeLetter cs),
        MoveHomog par ((MoveCode.decode μ).1.toMove Tab, (MoveCode.decode μ).2) := by
  have hf := qLayerEntries_flatten shiftE atomQ inst codeLetter Tab s hcomp hshift cs e 0
  simp only [Nat.zero_add] at hf
  have e1 : ((((qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map (qCodeInst inst codeLetter cs)).map
      MoveCode.decode).map fun μ => μ.1.toMove Tab) =
      (qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map
        (fun q => (codeMove Tab (qCodeInst inst codeLetter cs q)).1) := by
    simp only [List.map_map]
    rfl
  obtain ⟨h1, h2, -⟩ := PExpr.flatten_spec par hR
    (PExpr.retag e fun k => ((cs.getD (PExpr.occEquiv e k) 0 : Fin 4) : ZMod 4))
  refine ⟨by rw [e1, hf]; exact h1, by rw [e1, hf]; exact h2, fun μ hμ => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hμ
  obtain ⟨l, -, tb, htb, i, rfl⟩ := mem_qLayerEntries shiftE atomQ _ 0 q hq
  change MoveHomog par (codeMove Tab (qCodeInst inst codeLetter cs (shiftE l.1 tb.1, (tb.2, i))))
  rw [qCodeInst_shift shiftE inst codeLetter hshift cs l.1 (tb.1, (tb.2, i)), codeMove_shiftCode_pair,
    TypedRecord.moveHomog_shiftMove L par, qCodeInst_index]
  exact hH _ _ tb htb

end Layers

section Frames

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dA dB : Fin n → ℕ} (emb : ∀ x, Fin (dA x) → Fin (dB x))
  {K : Type} [CommRing K] (κ : K →+* ℂ)

/-- The frames of the embedding, mapped to the complex numbers, are the complex frames of the embedding. -/
theorem wordFrame_embFrame_map (w : List (Fin n)) (p : Path Λ w) :
    (wordFrame (embFrame (K := K) (Λ := Λ) emb) w p).map κ = wordFrame (embFrame (K := ℂ) (Λ := Λ) emb) w p := by
  ext j i
  rw [Matrix.map_apply, wordFrame_embFrame, wordFrame_embFrame]
  split_ifs <;> simp

end Frames

section EntryQ

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) (roleOf : Fin Tb.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → Gt)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {dQ dB : Fin Tb.letters → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (dB x)) (hemb : ∀ x, Function.Injective (emb x))
  {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q → Bf t a p q = 0)

/-- **The face labels around a labelled atom**, propagated from the outer face label `x` along its label references at
the tuples `zz`. -/
def qPathAt (zz : List (Fin D) × List (Fin D)) (x : J₀) (c : RefAtomL (withReaders Tb.signature) (1 + 2 * N)) :
    Path J₀ ((withReaders Tb.signature).input c.1) :=
  wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (c.2.2.1.map (refLab zz)))
    (c.2.2.2.map (refLab zz))

/-- **The local matrix of a labelled atom is its block** at the face labels around it, where they pass the atom. -/
theorem qRefMat_of_law (a : Fin kt → Fin D) (x : J₀) (c : RefAtomL (withReaders Tb.signature) (1 + 2 * N))
    (q : Path J₀ ((withReaders Tb.signature).output c.1))
    (h : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn a, List.ofFn a) (forgetL c)
      (qPathAt tagTr lineR (List.ofFn a, List.ofFn a) x c) = some q) :
    qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x c =
      Bf a (forgetL c) (qPathAt tagTr lineR (List.ofFn a, List.ofFn a) x c) q := by
  have hends := fibreLawP_keeps_ends lineR (tagSteps tagTr) ρ roleOf (List.ofFn a, List.ofFn a) (forgetL c) _ q h
  show locAtPath (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a)) c
    (qPathAt tagTr lineR (List.ofFn a, List.ofFn a) x c) = _
  unfold locAtPath
  rw [show (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a)).law c
    (qPathAt tagTr lineR (List.ofFn a, List.ofFn a) x c) = some q from h]
  exact if_pos hends

/-- **The local matrix of a labelled atom vanishes** where the face labels around it do not pass it. -/
theorem qRefMat_of_law_none (a : Fin kt → Fin D) (x : J₀) (c : RefAtomL (withReaders Tb.signature) (1 + 2 * N))
    (h : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn a, List.ofFn a) (forgetL c)
      (qPathAt tagTr lineR (List.ofFn a, List.ofFn a) x c) = none) :
    qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x c = 0 := by
  show locAtPath (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a)) c
    (qPathAt tagTr lineR (List.ofFn a, List.ofFn a) x c) = _
  unfold locAtPath
  rw [show (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a)).law c
    (qPathAt tagTr lineR (List.ofFn a, List.ofFn a) x c) = none from h]

include hemb in
/-- **The padded blocks read through the complex frames of the embedding are the blocks.** -/
theorem padBlk_frame_map (κ : L.K →+* ℂ) (a : Fin kt → Fin D) (c : RefAtom (withReaders Tb.signature))
    (p : Path J₀ ((withReaders Tb.signature).input c.1)) (q : Path J₀ ((withReaders Tb.signature).output c.1)) :
    (padBlk emb (Bf a) c p q).map κ * wordFrame (embFrame (K := ℂ) (Λ := J₀) emb) ((withReaders Tb.signature).input c.1) p =
      wordFrame (embFrame (K := ℂ) (Λ := J₀) emb) ((withReaders Tb.signature).output c.1) q * (Bf a c p q).map κ := by
  rw [← wordFrame_embFrame_map emb κ, ← wordFrame_embFrame_map emb κ, ← Matrix.map_mul, ← Matrix.map_mul,
    padBlk_frame emb hemb (Bf a) c p q]

include hinj hemb in
/-- **The entry at an outer face label is the value of the closed diagram with the local matrices** of its labelled
atoms at the face labels propagated from it. -/
theorem lvalB_lastTest_value (groups : List (Group N W))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩) (a : Fin kt → Fin D)
    (x : J₀) :
    lvalB (padBlk emb (Bf a)) (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
        (atLabel x, ()) (atLabel x, ()) =
      PExpr.value dQ (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x)
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0) () () := by
  have hb' : buildLayers ρ [.even] ((groups.take groups.length).flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ := by
    rw [List.take_length]; exact hb
  rw [← lvalB_prefix_forget ρ (stdConfig ρ.words) (padBlk emb (Bf a)) groups groups.length eb hb']
  exact lvalB_prefix_closed_ref ρ roleOf tagTr lineR _ (Bf a) (hsupp a) x hinj (stdConfig ρ.words) emb hemb groups eb hb

end EntryQ

end SymPlGH.Paper.Section17
