module

public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxt

/-!
# The step of a juxtaposition and of a tensor product of maps, at their constructions (C1) (Section 14.10,
Lemma 14.47)

The construction (C1) of a juxtaposition or of a tensor product of maps of the nodes `a` and `b` is the construction of
`a` followed by that of `b`; after the cups placed later it is the two constructions with cups in them. As a segment of
a construction of the disc of the root, the construction of `a` is followed by that of `b` and the rest, and the
construction of `b` stands after the discs and legs of that of `a`. The invariants of the two constructions give the
simulation of the tensor product of the two expansions by the segment (`NodeSimS.juxtBody`, with the regrouping of the
arms of a tensor on the side of the disc): `Record.nodeInvBody_tensor`, and the two kinds `Record.nodeInvBody_juxt`,
`Record.nodeInvBody_mtensor`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type}

theorem Body.append_assoc' : ∀ a b c : Body W A, (a.append b).append c = a.append (b.append c)
  | .nil, _, _ => rfl
  | .disc d r, b, c => by simp only [Body.append, Body.append_assoc' r b c]
  | .leg w r, b, c => by simp only [Body.append, Body.append_assoc' r b c]

theorem Body.valid_append_left (K : Kinds W A) : ∀ (a b : Body W A), (a.append b).Valid K → a.Valid K
  | .nil, _, _ => trivial
  | .disc _ r, b, h => ⟨h.1, Body.valid_append_left K r b h.2⟩
  | .leg _ r, b, h => Body.valid_append_left K r b h

theorem Body.valid_append_right (K : Kinds W A) : ∀ (a b : Body W A), (a.append b).Valid K → b.Valid K
  | .nil, _, h => h
  | .disc _ r, b, h => Body.valid_append_right K r b h.2
  | .leg _ r, b, h => Body.valid_append_right K r b h

theorem Disc.valid_local_body (K : Kinds W A) {q : List W} {lam : Option (Term W A)} {B : Body W A}
    (h : (Disc.local q lam B).Valid K) : B.Valid K := by
  cases lam with
  | none => exact h.1
  | some l => exact h.1

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Nest

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

theorem inLettersC_lnest_congr : ∀ (ts : List (CExpr R₀.signature)) (u v : CExpr R₀.signature),
    inLettersC X ws u = inLettersC X ws v → inLettersC X ws (lnest u ts) = inLettersC X ws (lnest v ts)
  | [], _, _, h => h
  | s :: ss, u, v, h => inLettersC_lnest_congr ss (.tensor u s) (.tensor v s) (by simp only [inLettersC, h])

theorem inLettersC_lnest_tensor : ∀ (ss : List (CExpr R₀.signature)) (t s : CExpr R₀.signature),
    inLettersC X ws (lnest (.tensor t s) ss) = inLettersC X ws t ++ inLettersC X ws (lnest s ss)
  | [], _, _ => rfl
  | s' :: ss, t, s => by
      show inLettersC X ws (lnest (.tensor (.tensor t s) s') ss) = _ ++ inLettersC X ws (lnest (.tensor s s') ss)
      rw [inLettersC_lnest_congr X ws ss (.tensor (.tensor t s) s') (.tensor t (.tensor s s'))
        (by simp only [inLettersC, List.append_assoc]), inLettersC_lnest_tensor ss t (.tensor s s')]

/-- The input letters of a right nested tensor product: those of the left nested factors, then those of the last. -/
theorem inLettersC_rnest : ∀ (ts : List (CExpr R₀.signature)) (t G : CExpr R₀.signature),
    inLettersC X ws (rnest (t :: ts) G) = inLettersC X ws (lnest t ts) ++ inLettersC X ws G
  | [], _, _ => rfl
  | s :: ss, t, G => by
      show inLettersC X ws t ++ inLettersC X ws (rnest (s :: ss) G) = inLettersC X ws (lnest (.tensor t s) ss) ++ _
      rw [inLettersC_rnest ss s G, inLettersC_lnest_tensor, List.append_assoc]

theorem outLettersC_lnest_congr : ∀ (ts : List (CExpr R₀.signature)) (u v : CExpr R₀.signature),
    outLettersC X ws u = outLettersC X ws v → outLettersC X ws (lnest u ts) = outLettersC X ws (lnest v ts)
  | [], _, _, h => h
  | s :: ss, u, v, h => outLettersC_lnest_congr ss (.tensor u s) (.tensor v s) (by simp only [outLettersC, h])

theorem outLettersC_lnest_tensor : ∀ (ss : List (CExpr R₀.signature)) (t s : CExpr R₀.signature),
    outLettersC X ws (lnest (.tensor t s) ss) = outLettersC X ws t ++ outLettersC X ws (lnest s ss)
  | [], _, _ => rfl
  | s' :: ss, t, s => by
      show outLettersC X ws (lnest (.tensor (.tensor t s) s') ss) = _ ++ outLettersC X ws (lnest (.tensor s s') ss)
      rw [outLettersC_lnest_congr X ws ss (.tensor (.tensor t s) s') (.tensor t (.tensor s s'))
        (by simp only [outLettersC, List.append_assoc]), outLettersC_lnest_tensor ss t (.tensor s s')]

/-- The output letters of a right nested tensor product: those of the left nested factors, then those of the last. -/
theorem outLettersC_rnest : ∀ (ts : List (CExpr R₀.signature)) (t G : CExpr R₀.signature),
    outLettersC X ws (rnest (t :: ts) G) = outLettersC X ws (lnest t ts) ++ outLettersC X ws G
  | [], _, _ => rfl
  | s :: ss, t, G => by
      show outLettersC X ws t ++ outLettersC X ws (rnest (s :: ss) G) = outLettersC X ws (lnest (.tensor t s) ss) ++ _
      rw [outLettersC_rnest ss s G, outLettersC_lnest_tensor, List.append_assoc]

theorem outPC_rnest (ts : List (CExpr R₀.signature)) (t G : CExpr R₀.signature) :
    outPC T X ws (rnest (t :: ts) G) = outPC T X ws G * outPC T X ws (lnest t ts) := by
  simp only [outPC, outLettersC_rnest, wordPerm_append]

theorem inPC_rnest (ts : List (CExpr R₀.signature)) (t G : CExpr R₀.signature) :
    inPC T X ws (rnest (t :: ts) G) = inPC T X ws G * inPC T X ws (lnest t ts) := by
  simp only [inPC, inLettersC_rnest, wordPerm_append]

/-- The output permutation of a right nested tensor product before `G`, against the same factors before `E`, an
expression with the output permutation one. -/
theorem outPC_rnest_of (E : CExpr R₀.signature) (hE : outPC T X ws E = 1) :
    ∀ (fs : List (CExpr R₀.signature)) (G : CExpr R₀.signature),
      outPC T X ws (rnest fs G) = outPC T X ws G * outPC T X ws (rnest fs E)
  | [], G => by simp [rnest, hE]
  | f :: fs, G => by
      show outPC T X ws (.tensor f (rnest fs G)) = _ * outPC T X ws (.tensor f (rnest fs E))
      rw [outPC_tensor, outPC_tensor, outPC_rnest_of E hE fs G, mul_assoc]

theorem inLettersC_rnest_of (E : CExpr R₀.signature) (hE : inLettersC X ws E = []) :
    ∀ (fs : List (CExpr R₀.signature)) (G : CExpr R₀.signature),
      inLettersC X ws (rnest fs G) = inLettersC X ws (rnest fs E) ++ inLettersC X ws G
  | [], G => by simp [rnest, hE]
  | f :: fs, G => by
      show inLettersC X ws f ++ inLettersC X ws (rnest fs G) = (inLettersC X ws f ++ _) ++ _
      rw [inLettersC_rnest_of E hE fs G, List.append_assoc]

theorem leafCount_lnest : ∀ (ts : List (CExpr R₀.signature)) (t : CExpr R₀.signature),
    leafCount (lnest t ts) = leafCount t + (ts.map leafCount).sum
  | [], _ => by simp [lnest]
  | s :: ss, t => by
      show leafCount (lnest (.tensor t s) ss) = _
      rw [leafCount_lnest ss (.tensor t s)]; simp [leafCount, Nat.add_assoc]

theorem nVars_lnest : ∀ (ts : List (CExpr R₀.signature)) (t : CExpr R₀.signature),
    nVars (lnest t ts) = nVars t + (ts.map nVars).sum
  | [], _ => by simp [lnest]
  | s :: ss, t => by
      show nVars (lnest (.tensor t s) ss) = _
      rw [nVars_lnest ss (.tensor t s)]; simp [nVars, CExpr.varKinds, Nat.add_assoc]

variable {d : ℕ} {outP : CExpr R₀.signature → H} {ρ : H} {c : CExpr R₀.signature}

/-- **The last factor of a right nested tensor product at its place.** -/
theorem PosAtL.rnest : ∀ (fs : List (CExpr R₀.signature)) (G : CExpr R₀.signature) (o i vb : ℕ) (l : H),
    PosAtL outP ρ c (rnest fs G) o i vb l →
      ∃ i', PosAtL outP ρ c G (o + (fs.map leafCount).sum) i' (vb + (fs.map nVars).sum) l
  | [], _, o, i, vb, l, h => ⟨i, by simp only [List.map_nil, List.sum_nil, Nat.add_zero]; exact h⟩
  | f :: fs, G, o, i, vb, l, h => by
      obtain ⟨i', h'⟩ := PosAtL.rnest fs G _ _ _ l (PosAtL.tens_r (f := f) h)
      exact ⟨i', by simpa [Nat.add_assoc] using h'⟩

theorem compressedBase_rnest : ∀ (fs : List (CExpr R₀.signature)) (G : CExpr R₀.signature) (o : ℕ),
    compressedBase (rnest fs G) (tensRs fs.length) o = o + (fs.map leafCount).sum
  | [], _, o => by simp [compressedBase, tensRs]
  | f :: fs, G, o => by
      show compressedBase (rnest fs G) (tensRs fs.length) (o + leafCount f) = _
      rw [compressedBase_rnest fs G]; simp [Nat.add_assoc]

end Nest

section BodyFacts

variable {P : PlusData} (Cat : PlusCatalogue P) (ws₀ : WordProgram)

theorem length_bodyFactors : ∀ b : Body Letter (Section14Composite.Piece P),
    (bodyFactors Cat ws₀ b).length = b.items.length
  | .nil => rfl
  | .disc _ r => by simp [bodyFactors, Body.items, length_bodyFactors r]
  | .leg _ r => by simp [bodyFactors, Body.items, length_bodyFactors r]

theorem bodyFactors_ne_nil : ∀ {b : Body Letter (Section14Composite.Piece P)}, b ≠ .nil →
    ∃ t ts, bodyFactors Cat ws₀ b = t :: ts
  | .nil, h => absurd rfl h
  | .disc _ _, _ => ⟨_, _, rfl⟩
  | .leg _ _, _ => ⟨_, _, rfl⟩

theorem partsDen_body_append_left : ∀ (a b : Body Letter (Section14Composite.Piece P)),
    PartsDen Cat ws₀ ((a.append b).term (plusKinds Cat ws₀)) → PartsDen Cat ws₀ (a.term (plusKinds Cat ws₀))
  | .nil, _, _ => partsDen_ident_iff.mpr (fun _ h => by simp at h)
  | .disc _ r, b, h => by
      have h' := partsDen_tensor_iff.mp h
      exact partsDen_tensor_iff.mpr ⟨h'.1, partsDen_body_append_left r b h'.2⟩
  | .leg _ r, b, h => by
      have h' := partsDen_tensor_iff.mp h
      exact partsDen_tensor_iff.mpr ⟨h'.1, partsDen_body_append_left r b h'.2⟩

theorem partsDen_body_append_right : ∀ (a b : Body Letter (Section14Composite.Piece P)),
    PartsDen Cat ws₀ ((a.append b).term (plusKinds Cat ws₀)) → PartsDen Cat ws₀ (b.term (plusKinds Cat ws₀))
  | .nil, _, h => h
  | .disc _ r, b, h => partsDen_body_append_right r b (partsDen_tensor_iff.mp h).2
  | .leg _ r, b, h => partsDen_body_append_right r b (partsDen_tensor_iff.mp h).2

theorem partsDen_local_body {q : Word} {lam : Option (Term Letter (Section14Composite.Piece P))}
    {B : Body Letter (Section14Composite.Piece P)}
    (h : PartsDen Cat ws₀ ((Disc.local q lam B).term (plusKinds Cat ws₀))) :
    PartsDen Cat ws₀ (B.term (plusKinds Cat ws₀)) := by
  cases lam with
  | none => exact h
  | some l => exact (partsDen_comp_iff.mp h).2

/-- **A segment of a construction (C1) of the family of a valid root whose parts denote their values** has as many
letters at the target of its written-out term as in its front. -/
theorem body_runTgt_length {root : Disc Letter (Section14Composite.Piece P)} {Pd : List Step} {q : Word}
    {lam : Option (Term Letter (Section14Composite.Piece P))}
    {Bpre Bseg Bpost : Body Letter (Section14Composite.Piece P)}
    (hfam : FamDiscAt root Pd (.local q lam (Bpre.append (Bseg.append Bpost))))
    (hv : root.Valid (plusKinds Cat ws₀)) (hd : PartsDen Cat ws₀ (root.term (plusKinds Cat ws₀))) (o : ℕ) :
    (runTgt (Cat.plusProgram ws₀) (flatten Cat ws₀ (Bseg.term (plusKinds Cat ws₀))) o).length =
      (Bseg.front (plusKinds Cat ws₀)).length := by
  have hvB := Disc.valid_local_body _ (hfam.valid hv)
  have hvS := Body.valid_append_left _ _ _ (Body.valid_append_right _ _ _ hvB)
  have hdB := partsDen_local_body Cat ws₀ (hfam.partsDen hd)
  have hdS := partsDen_body_append_left Cat ws₀ _ _ (partsDen_body_append_right Cat ws₀ _ _ hdB)
  rw [hdS.runTgt_length, (Body.term_typed _ Bseg hvS).2.2]

end BodyFacts

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐁" t:arg => flatten Cat r.program (Body.term 𝐊 t)
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐒" => NodeSimS T code act 𝐈 𝐎 X (𝐖) passes 𝐌 U (Record.plusD Cat K r) 𝐜𝐃 yT yD

/-- **The step of a tensor product of two nodes at its construction (C1)** (a juxtaposition, a tensor product of maps):
from the invariants of the constructions of the two nodes and their places as segments (`hdec`: the construction of the
first, not empty, followed by that of the second), the invariant of its construction; `hassoc` regroups the arms of a
tensor on the side of the disc. -/
theorem Record.nodeInvBody_tensor {i o a b : ℕ}
    (hxc : a < i ∧ b < i ∧ Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b))
    (hact : ∀ t, act t 1 = 1)
    (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      𝐒 σ tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐒 σ tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hv : Δr.Valid 𝐊) (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (Ba Bb : Body Letter (Section14Composite.Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry),
        Bimg = Ba.append Bb ∧ Ba ≠ .nil ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length,
          σ k = tensorσ (runTgt (𝐖) (Record.xAt Cat K r a) o).length (Ba.front 𝐊).length σa σb k) ∧
        Record.DLinkBody Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o) Pth Ba
          (Bb.append Bpost) σa Ea ∧
        Record.DLinkBody Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
          (Pth ++ tensRs Ba.items.length) Bb Bpost σb Eb)
    (hIa : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o := by
  intro iT vbT lT hT Pth Bimg Bpost σ E' hlink iD vbD lD hD hl
  obtain ⟨ha, hb, hx⟩ := hxc
  have hsub := Record.dLinkBody_sub hlink
  obtain ⟨Ba, Bb, σa, σb, Ea, Eb, rfl, hne, hag, hla, hlb⟩ := hdec Pth Bimg Bpost σ E' hlink
  obtain ⟨-, -, ⟨Pd, q, lam, Bpre, hfam, -⟩, -, -⟩ := hlink
  obtain ⟨t, ts, hf⟩ := bodyFactors_ne_nil Cat r.program hne
  have hpost : 𝐎 (flatten Cat r.program (.ident [] : Term Letter (Section14Composite.Piece P))) = 1 := he0.2.1
  have hpost' : 𝐎 (Cat.idPorts r.program []) = 1 := hpost
  have hin0 : inLettersC X (𝐖) (Cat.idPorts r.program []) = [] := he0.1
  have hoL := Record.childOff_tens_l (o := o) hx
  have hoR := Record.childOff_tens_r (o := o) hx
  rw [hx] at hT
  -- the written-out segment and the rest
  have hterm : 𝐁 ((Ba.append Bb).append Bpost) = rnest (t :: ts) (𝐁 (Bb.append Bpost)) := by
    rw [Body.append_assoc', flatten_body_append, hf]
  have hBa : 𝐁 Ba = rnest (t :: ts) (Cat.idPorts r.program []) := by rw [flatten_body_term, hf]
  -- the second node as a segment after the discs and legs of the first
  have hbaseB : compressedBase (𝐜𝐃) (Pth ++ tensRs Ba.items.length) 0 =
      compressedBase (𝐜𝐃) Pth 0 + leafCount (lnest t ts) := by
    rw [compressedBase_append_of _ _ _ _ _ hsub, hterm, ← length_bodyFactors Cat r.program Ba, hf,
      compressedBase_rnest, leafCount_lnest]
    simp
  rw [hterm] at hD
  obtain ⟨iB, hDB⟩ := PosAtL.rnest (t :: ts) _ _ _ _ _ hD
  have hsumL : ((t :: ts).map leafCount).sum = leafCount (lnest t ts) := by
    rw [leafCount_lnest]; simp
  have hsumV : ((t :: ts).map nVars).sum = nVars (lnest t ts) := by
    rw [nVars_lnest]; simp
  rw [hsumL, hsumV, ← hbaseB] at hDB
  have hB := hIb _ _ _ (hoR ▸ hT.tens_r) _ _ _ _ _ hlb _ _ _ hDB hl
  rw [hoR, hbaseB] at hB
  -- the first node as a segment before that of the second and the rest
  have hD' : PosAtL 𝐎 1 (𝐜𝐃) (𝐁 (Ba.append (Bb.append Bpost))) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD := by
    rw [flatten_body_append, hf]; exact hD
  have houtBB : 𝐎 (𝐁 (Bb.append Bpost)) = 𝐎 (𝐁 Bpost) * 𝐎 (𝐁 Bb) := by
    rw [flatten_body_append, outPC_rnest_of T X (𝐖) _ hpost', ← flatten_body_term]
  have hlA : permLift (𝐎 (Record.xAt Cat K r b)) lT = permLift (𝐎 (𝐁 (Bb.append Bpost))) lD := by
    rw [houtBB, hB.2.2, hl]; simp only [permLift, mul_inv_rev, mul_assoc]
  have hA := hIa _ _ _ (hoL ▸ hT.tens_l) _ _ _ _ _ hla _ _ _ hD' hlA
  rw [hoL] at hA
  -- the tensor product
  have hlet : inLettersC X (𝐖) (Record.xAt Cat K r a) = inLettersC X (𝐖) (lnest t ts) := by
    rw [hA.2.1, hBa, inLettersC_rnest, hin0, List.append_nil]
  have hout : 𝐎 (Record.xAt Cat K r a) = 𝐎 (lnest t ts) := by
    rw [hA.2.2, hBa, outPC_rnest, hpost', one_mul]
  have hin : 𝐈 (Record.xAt Cat K r a) = 𝐈 (lnest t ts) := by simp only [inPC, hlet]
  have hlB : permLift (𝐎 (Record.xAt Cat K r b)) lT =
      permLift (𝐎 (𝐁 Bb)) (permLift (𝐎 (𝐁 Bpost)) lD) := by
    rw [hB.2.2, hl]
  have hcomp := NodeSimS.juxtBody (ws₀ := r.program) hassoc hact hf hA.1
    (by rw [hpost', houtBB]; simp only [permLift, mul_inv_rev, inv_one, one_mul, mul_assoc]) hB.1 hlet
    (by rw [hin, hlB]) (by rw [hin, hout, hlB])
  have hlenA : (runTgt (𝐖) (lnest t ts) (compressedBase (𝐜𝐃) Pth 0)).length = (Ba.front 𝐊).length := by
    have h1 := body_runTgt_length Cat r.program (Bpost := Bb.append Bpost)
      (by rw [Body.append_assoc'] at hfam; exact hfam) hv hd (compressedBase (𝐜𝐃) Pth 0)
    rw [hBa, length_runTgt_outLettersC X, outLettersC_rnest] at h1
    rw [length_runTgt_outLettersC X, ← h1, List.length_append]
    have : (outLettersC X (𝐖) (Cat.idPorts r.program [])).length = 0 := by
      rw [← length_runTgt_outLettersC X (𝐖) _ 0, runTgt_idPorts_nil]; rfl
    omega
  rw [hx] at hag ⊢
  refine ⟨hcomp.congr_σ_lt fun k hk => by rw [hlenA, hag k hk], ?_, ?_⟩
  · show inLettersC X (𝐖) (Record.xAt Cat K r a) ++ inLettersC X (𝐖) (Record.xAt Cat K r b) = _
    rw [flatten_body_append, inLettersC_rnest_of X (𝐖) _ hin0, ← flatten_body_term, hA.2.1, hB.2.1]
  · rw [outPC_tensor, flatten_body_append, outPC_rnest_of T X (𝐖) _ hpost', ← flatten_body_term, hA.2.2, hB.2.2]

/-- **The step of a juxtaposition at its construction (C1)** (`Record.nodeInvBody_tensor`). -/
theorem Record.nodeInvBody_juxt {i o a b : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.juxt a b))
    (hact : ∀ t, act t 1 = 1)
    (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      𝐒 σ tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐒 σ tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hv : Δr.Valid 𝐊) (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (Ba Bb : Body Letter (Section14Composite.Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry),
        Bimg = Ba.append Bb ∧ Ba ≠ .nil ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length,
          σ k = tensorσ (runTgt (𝐖) (Record.xAt Cat K r a) o).length (Ba.front 𝐊).length σa σb k) ∧
        Record.DLinkBody Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o) Pth Ba
          (Bb.append Bpost) σa Ea ∧
        Record.DLinkBody Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
          (Pth ++ tensRs Ba.items.length) Bb Bpost σb Eb)
    (hIa : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o :=
  Record.nodeInvBody_tensor (Record.xAt_juxt hw he) hact hassoc he0 hv hd hdec hIa hIb

/-- **The step of a tensor product of maps at its construction (C1)** (`Record.nodeInvBody_tensor`). -/
theorem Record.nodeInvBody_mtensor {i o a b : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.mtensor a b))
    (hact : ∀ t, act t 1 = 1)
    (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      𝐒 σ tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐒 σ tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hv : Δr.Valid 𝐊) (hd : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (Ba Bb : Body Letter (Section14Composite.Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry),
        Bimg = Ba.append Bb ∧ Ba ≠ .nil ∧
        (∀ k < (runTgt (𝐖) (Record.xAt Cat K r i) o).length,
          σ k = tensorσ (runTgt (𝐖) (Record.xAt Cat K r a) o).length (Ba.front 𝐊).length σa σb k) ∧
        Record.DLinkBody Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o) Pth Ba
          (Bb.append Bpost) σa Ea ∧
        Record.DLinkBody Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
          (Pth ++ tensRs Ba.items.length) Bb Bpost σb Eb)
    (hIa : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr b
      (Record.childOff Cat K r i [Step.tens_r] o)) :
    Record.NodeInvBody Cat K r leg cands ext extMap T code act 𝐈 𝐎 X passes U yT yD Δr i o :=
  Record.nodeInvBody_tensor (Record.xAt_mtensor hw he) hact hassoc he0 hv hd hdec hIa hIb

end SymPlGH.Paper.Section14Record
