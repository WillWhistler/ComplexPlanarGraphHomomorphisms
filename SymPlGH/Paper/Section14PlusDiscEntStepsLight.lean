module

public import SymPlGH.Paper.Section14PlusDiscEntInv
public import SymPlGH.Paper.Section14PlusDiscNodeStepScalar
public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxtAt
public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxtBody

/-!
# The typed letters of the images at the nodes without parts of their own (Section 14.10, Lemma 14.47)

A scalar times a node, an application, a composite of maps kept as a composite, a juxtaposition and a tensor product of
maps have no leaves of their own in `D⁺`: their expansions are those of their nodes, composed or side by side. The
places of the parts of the nodes in the disc of the node are those used for the simulation (`Record.nodeInvDisc_comp_at`,
`Record.nodeInvDisc_tensor_at`, `Record.nodeInvBody_tensor`, `Record.nodeInvPort_mtensor`), with the same right lifts,
and the typed letters of the expansion are at their images as soon as those of the nodes are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Generic

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)}

/-- **The disc of a scalar times a node** has its typed letters at their images as the disc of the node. -/
theorem Record.entInvDisc_scalar {i o a s : ℕ} (he : r.exprs[i]? = some (.scalar s a)) (ha : a < i)
    (hI : Record.EntInvDisc Cat K r leg cands ext extMap T inProgram outP X U Δr a (Record.childOff Cat K r i [] o)) :
    Record.EntInvDisc Cat K r leg cands ext extMap T inProgram outP X U Δr i o := by
  rw [Record.childOff_nil] at hI
  unfold Record.EntInvDisc Record.DLinkDisc at hI ⊢
  rw [Record.xAt_scalar Cat K r he ha, Record.partsAt'_scalar Cat K r leg cands he ha,
    Record.letterEs'_scalar Cat K r leg cands ext he ha o]
  exact hI

/-- **The construction (C1) of a scalar times a node**, as that of the node. -/
theorem Record.entInvBody_scalar {i o a s : ℕ} (he : r.exprs[i]? = some (.scalar s a)) (ha : a < i)
    (hI : Record.EntInvBody Cat K r leg cands ext extMap T inProgram outP X U Δr a (Record.childOff Cat K r i [] o)) :
    Record.EntInvBody Cat K r leg cands ext extMap T inProgram outP X U Δr i o := by
  rw [Record.childOff_nil] at hI
  unfold Record.EntInvBody Record.DLinkBody at hI ⊢
  rw [Record.xAt_scalar Cat K r he ha, Record.partsAt'_scalar Cat K r leg cands he ha,
    Record.letterEs'_scalar Cat K r leg cands ext he ha o]
  exact hI

/-- **The local tensor in its port of a scalar times a node**, as that of the node. -/
theorem Record.entInvPort_scalar {i o a s : ℕ} (he : r.exprs[i]? = some (.scalar s a)) (ha : a < i)
    (hI : Record.EntInvPort Cat K r leg cands ext extMap T inProgram outP X U Δr a (Record.childOff Cat K r i [] o)) :
    Record.EntInvPort Cat K r leg cands ext extMap T inProgram outP X U Δr i o := by
  rw [Record.childOff_nil] at hI
  unfold Record.EntInvPort Record.DLinkPort at hI ⊢
  rw [Record.xAt_scalar Cat K r he ha, Record.partsAt'_scalar Cat K r leg cands he ha,
    Record.letterEs'_scalar Cat K r leg cands ext he ha o]
  exact hI

/-- **A scalar times a node** has the invariant of the node. -/
theorem Record.entInv_scalar {i o a s : ℕ} (he : r.exprs[i]? = some (.scalar s a)) (ha : a < i)
    (hI : Record.EntInv Cat K r leg cands ext extMap T inProgram outP X U Δr a (Record.childOff Cat K r i [] o)) :
    Record.EntInv Cat K r leg cands ext extMap T inProgram outP X U Δr i o :=
  ⟨Record.entInvDisc_scalar he ha hI.1, Record.entInvBody_scalar he ha hI.2.1, Record.entInvPort_scalar he ha hI.2.2⟩

/-- **A juxtaposition has no local tensor in its port.** -/
theorem Record.entInvPort_juxt {i o a b : ℕ} (he : r.exprs[i]? = some (.juxt a b)) :
    Record.EntInvPort Cat K r leg cands ext extMap T inProgram outP X U Δr i o := by
  intro iT vbT lT hT Pth t hlink
  have h := hlink.1
  rw [Record.partsAt'_juxt_port Cat K r leg cands he] at h
  cases h

end Generic

section Steps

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
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)
local notation "𝐄𝐃" => Record.EntInvDisc Cat K r leg cands ext extMap T 𝐈 𝐎 X U Δr
local notation "𝐄𝐁" => Record.EntInvBody Cat K r leg cands ext extMap T 𝐈 𝐎 X U Δr
local notation "𝐄𝐏" => Record.EntInvPort Cat K r leg cands ext extMap T 𝐈 𝐎 X U Δr

/-- **The construction (C1) of a node that is its disc alone**, from the invariant of its disc and the places of the
disc of its segments (`hconv`). -/
theorem Record.entInvBody_of_disc {i o : ℕ}
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'')
    (hinv : 𝐄𝐃 i o) : 𝐄𝐁 i o := by
  intro iT vbT lT hT Pth Bimg Bpost σ E' hlink iD vbD lD hD hl
  have hsub := Record.dLinkBody_sub hlink
  obtain ⟨F, E'', rfl, hF⟩ := hconv Pth _ Bpost σ E' hlink
  have ht : flatten Cat r.program (((Body.disc F .nil).append Bpost).term 𝐊) =
      .tensor (flatten Cat r.program (F.term 𝐊)) (flatten Cat r.program (Bpost.term 𝐊)) := by
    simp [Body.append, Body.term, flatten]
  rw [ht] at hsub hD
  have hb : compressedBase (𝐜𝐃) (Pth ++ [Step.tens_l]) 0 = compressedBase (𝐜𝐃) Pth 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsub]; simp [compressedBase]
  exact hinv _ _ _ hT _ _ _ _ hF _ _ _ (hb ▸ hD.tens_l) hl

/-- **The invariant of a node whose parts are a disc alone**, from the invariant of its disc. -/
theorem Record.entInv_of_discParts {i o : ℕ} {Δ : Disc Letter (Section14Composite.Piece P)}
    (hP : Record.partsAt' Cat leg cands K r i = discParts Δ)
    (hconv : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands ext Δr i o (Pth ++ [Step.tens_l]) F σ E'')
    (hinv : 𝐄𝐃 i o) : Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 X U Δr i o := by
  refine ⟨hinv, Record.entInvBody_of_disc hconv hinv, ?_⟩
  intro _ _ _ _ _ _ hl
  obtain ⟨ht, -⟩ := hl
  rw [hP] at ht
  cases ht

/-- **The step of a tensor product of two nodes at its construction (C1)**: from the invariants of the constructions of
the two nodes at their places as segments (`hdec`, as for `Record.nodeInvBody_tensor`) and the output permutations of the
second (`hIb'`, from the typing of the parts). -/
theorem Record.entInvBody_tensor {i o a b : ℕ}
    (hxc : a < i ∧ b < i ∧ Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b))
    (he0 : Blank T X (𝐖) (flatten Cat r.program (.ident [])))
    (hdec : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∃ (Ba Bb : Body Letter (Section14Composite.Piece P)) (σa σb : ℕ → ℕ) (Ea Eb : List LetterEntry),
        Bimg = Ba.append Bb ∧ Ba ≠ .nil ∧
        Record.DLinkBody Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o) Pth Ba
          (Bb.append Bpost) σa Ea ∧
        Record.DLinkBody Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
          (Pth ++ tensRs Ba.items.length) Bb Bpost σb Eb)
    (hIa : 𝐄𝐁 a (Record.childOff Cat K r i [Step.tens_l] o)) (hIb : 𝐄𝐁 b (Record.childOff Cat K r i [Step.tens_r] o))
    (hIb' : ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr b
      (Record.childOff Cat K r i [Step.tens_r] o) Pth Bimg Bpost σ E' →
      𝐎 (Record.xAt Cat K r b) = 𝐎 (flatten Cat r.program (Bimg.term 𝐊))) :
    𝐄𝐁 i o := by
  intro iT vbT lT hT Pth Bimg Bpost σ E' hlink iD vbD lD hD hl
  obtain ⟨ha, hb, hx⟩ := hxc
  have hsub := Record.dLinkBody_sub hlink
  obtain ⟨Ba, Bb, σa, σb, Ea, Eb, rfl, hne, hla, hlb⟩ := hdec Pth Bimg Bpost σ E' hlink
  obtain ⟨t, ts, hf⟩ := bodyFactors_ne_nil Cat r.program hne
  have hpost : 𝐎 (flatten Cat r.program (.ident [] : Term Letter (Section14Composite.Piece P))) = 1 := he0.2.1
  have hpost' : 𝐎 (Cat.idPorts r.program []) = 1 := hpost
  have hoL := Record.childOff_tens_l (o := o) hx
  have hoR := Record.childOff_tens_r (o := o) hx
  rw [hx] at hT
  have hterm : 𝐁 ((Ba.append Bb).append Bpost) = rnest (t :: ts) (𝐁 (Bb.append Bpost)) := by
    rw [Body.append_assoc', flatten_body_append, hf]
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
  have hB' := hIb' _ _ _ _ _ hlb
  rw [hoR] at hB
  have hD' : PosAtL 𝐎 1 (𝐜𝐃) (𝐁 (Ba.append (Bb.append Bpost))) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD := by
    rw [flatten_body_append, hf]; exact hD
  have houtBB : 𝐎 (𝐁 (Bb.append Bpost)) = 𝐎 (𝐁 Bpost) * 𝐎 (𝐁 Bb) := by
    rw [flatten_body_append, outPC_rnest_of T X (𝐖) _ hpost', ← flatten_body_term]
  have hlA : permLift (𝐎 (Record.xAt Cat K r b)) lT = permLift (𝐎 (𝐁 (Bb.append Bpost))) lD := by
    rw [houtBB, hB', hl]; simp only [permLift, mul_inv_rev, mul_assoc]
  have hA := hIa _ _ _ (hoL ▸ hT.tens_l) _ _ _ _ _ hla _ _ _ hD' hlA
  rw [hoL] at hA
  rw [hx]
  exact Record.entSim_tensor hA hB

/-- **The step of a construction (C1) of an application or a composite of maps at the disc of the root**: from the
invariants of the first node at its local tensor in its port and of the second at its construction, at their places in
the disc of the node after the cups placed later (`hdec`, as for `Record.nodeInvDisc_comp_at`). -/
theorem Record.entInvDisc_comp_at (code : RT.Perms ↪ Fin d) {i o m a : ℕ}
    (hxc : a < i ∧ m < i ∧ Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r m))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
        (l : Term Letter (Section14Composite.Piece P)) (B : Body Letter (Section14Composite.Piece P))
        (Eb : List LetterEntry),
        EndWrap 𝐊 G F Wp s ∧ G = .local (l.src 𝐊) (some l) B ∧
        Record.DLinkPort Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.compL] o)
          (Pth ++ Wp ++ [Step.compL]) l ∧
        Record.DLinkBody Cat K r leg cands ext Δr m (Record.childOff Cat K r i [Step.compR] o)
          (Pth ++ Wp ++ [Step.compR]) B .nil σG Eb)
    (hIa : Record.EntInvPort Cat K r leg cands ext extMap T (inPC T P.X (𝐖)) (outPC T P.X (𝐖)) P.X U Δr a
      (Record.childOff Cat K r i [Step.compL] o))
    (hIm : Record.EntInvBody Cat K r leg cands ext extMap T (inPC T P.X (𝐖)) (outPC T P.X (𝐖)) P.X U Δr m
      (Record.childOff Cat K r i [Step.compR] o)) :
    Record.EntInvDisc Cat K r leg cands ext extMap T (inPC T P.X (𝐖)) (outPC T P.X (𝐖)) P.X U Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  obtain ⟨ha, hm, hx⟩ := hxc
  obtain ⟨G, Wp, s, σG, l, B, Eb, hwr, rfl, hpa, hbm⟩ := hdec Pth F σ E' hlink
  obtain ⟨Δ, -, hfam, -, -⟩ := hlink
  have hdF : PartsDen Cat r.program (F.term 𝐊) := FamDiscAt.partsDen hfam hdR
  have he0 := blank_emptyId Cat r.program T
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 (.local (l.src 𝐊) (some l) B)) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hwr
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hwr hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.local (l.src 𝐊) (some l) B) = .comp (flatten Cat r.program l) (flatten Cat r.program (B.term 𝐊)) := by
    simp [Disc.term, flatten]
  rw [hGt] at hG hsubG
  have hbL : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compL]) 0 = compressedBase (𝐜𝐃) (Pth ++ Wp) 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  have hbR : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compR]) 0 =
      compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (flatten Cat r.program l) := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  rw [hx] at hT
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
    simp [Record.childOff, hx, compressedBase]
  have hoR : Record.childOff Cat K r i [Step.compR] o = o + leafCount (Record.xAt Cat K r a) := by
    simp [Record.childOff, hx, compressedBase]
  have hA := hIa _ _ _ (hoL ▸ hT.compL) _ _ hpa _ _ _ (hbL ▸ hG.compL) hl
  have hnil : B.append .nil = B := Body.append_nil' B
  have hpost : outPC T P.X (𝐖) (flatten Cat r.program (Body.term 𝐊 (.nil : Body Letter (Section14Composite.Piece P))))
      = 1 := he0.2.1
  have hM := hIm _ _ _ (hoR ▸ hT.compR) _ _ _ _ _ hbm _ _ _ (by rw [hnil, hbR]; exact hG.compR)
    (by rw [hpost]; simp [permLift, hl])
  rw [hoR] at hM
  rw [hoL] at hA
  rw [hx]
  exact Record.entSim_comp hA hM

/-- **The step of a tensor product of two nodes at its disc, at the disc of the root**: from the invariants of the discs
of the two nodes at their places in the inner image of the disc of the node (`hdec`, as for
`Record.nodeInvDisc_tensor_at`) and the output permutations of the second (`hIb'`, from the typing of the parts). -/
theorem Record.entInvDisc_tensor_at (code : RT.Perms ↪ Fin d) {i o a b : ℕ}
    (hxc : a < i ∧ b < i ∧ Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hdec : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ (da db G : Disc Letter (Section14Composite.Piece P)) (Wp : List Step) (s σG : ℕ → ℕ)
        (Fa Fb : Disc Letter (Section14Composite.Piece P)) (τa τb : ℕ → ℕ) (Ea Eb : List LetterEntry),
        (Record.partsAt' Cat leg cands K r a).disc = some da ∧ (Record.partsAt' Cat leg cands K r b).disc = some db ∧
        EndWrap (𝐊) G F Wp s ∧ G = .local (da.port ++ (db.port ++ [])) none (.disc Fa (.disc Fb .nil)) ∧
        (∀ j < (da.front (𝐊)).length + (db.front (𝐊)).length, σ j = s (σG j)) ∧
        (∀ j, σG j = tensorσ (da.front (𝐊)).length (Fa.front (𝐊)).length τa τb j) ∧
        (∀ j < (da.front (𝐊)).length + (db.front (𝐊)).length, σG j < (G.front (𝐊)).length) ∧
        Record.DLinkDisc Cat K r leg cands ext Δr a (Record.childOff Cat K r i [Step.tens_l] o)
          (Pth ++ Wp ++ [Step.tens_l]) Fa τa Ea ∧
        Record.DLinkDisc Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
          (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) Fb τb Eb)
    (hIa : Record.EntInvDisc Cat K r leg cands ext extMap T (inPC T P.X (𝐖)) (outPC T P.X (𝐖)) P.X U Δr a
      (Record.childOff Cat K r i [Step.tens_l] o))
    (hIb : Record.EntInvDisc Cat K r leg cands ext extMap T (inPC T P.X (𝐖)) (outPC T P.X (𝐖)) P.X U Δr b
      (Record.childOff Cat K r i [Step.tens_r] o))
    (hIb' : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o)
      Pth F σ E' → outPC T P.X (𝐖) (Record.xAt Cat K r b) = outPC T P.X (𝐖) (𝐅 F)) :
    Record.EntInvDisc Cat K r leg cands ext extMap T (inPC T P.X (𝐖)) (outPC T P.X (𝐖)) P.X U Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  obtain ⟨ha, hb, hx⟩ := hxc
  obtain ⟨da, db, G, Wp, s, σG, Fa, Fb, σa, σb, Ea, Eb, hda, hdb, hwr, rfl, hag, hσG, -, hla, hlb⟩ :=
    hdec Pth F σ E' hlink
  obtain ⟨Δ, -, hfam, -, -⟩ := hlink
  have hdF : PartsDen Cat r.program (F.term 𝐊) := FamDiscAt.partsDen hfam hdR
  have he0 := blank_emptyId Cat r.program T
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) =
      some (𝐅 (.local (da.port ++ (db.port ++ [])) none (.disc Fa (.disc Fb .nil)))) := by
    rw [compressedSub_append_bind, hF]; exact EndWrap.sub hwr
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hwr hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.local (da.port ++ (db.port ++ [])) none (.disc Fa (.disc Fb .nil))) =
      .tensor (𝐅 Fa) (.tensor (𝐅 Fb) (flatten Cat r.program (.ident []))) := rfl
  rw [hGt] at hG hsubG
  have hbL : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.tens_l]) 0 = compressedBase (𝐜𝐃) (Pth ++ Wp) 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  have hbR : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.tens_r, Step.tens_l]) 0 =
      compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐅 Fa) := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  have hoL := Record.childOff_tens_l (o := o) hx
  have hoR := Record.childOff_tens_r (o := o) hx
  rw [hx] at hT
  have hpost : outPC T P.X (𝐖) (flatten Cat r.program (.ident [] : Term Letter (Section14Composite.Piece P))) = 1 :=
    he0.2.1
  have hlB : lT = permLift (outPC T P.X (𝐖) (flatten Cat r.program (.ident [] : Term Letter
      (Section14Composite.Piece P)))) lD := by
    rw [hpost]; simp [permLift, hl]
  have hB := hIb _ _ _ (hoR ▸ hT.tens_r) _ _ _ _ hlb _ _ _ (hbR ▸ hG.tens_r.tens_l) hlB
  have hB' := hIb' _ _ _ _ hlb
  rw [hoR] at hB
  have hlA : permLift (outPC T P.X (𝐖) (Record.xAt Cat K r b)) lT =
      permLift (outPC T P.X (𝐖) (.tensor (𝐅 Fb) (flatten Cat r.program (.ident [])))) lD := by
    rw [outPC_tensor, hpost, one_mul, hB', hl]
  have hA := hIa _ _ _ (hoL ▸ hT.tens_l) _ _ _ _ hla _ _ _ (hbL ▸ hG.tens_l) hlA
  rw [hoL] at hA
  rw [hx]
  exact Record.entSim_tensor hA hB

/-- **The step of a tensor product of maps at its local tensor in its port**: from the invariants of the local tensors
of the two nodes and the output permutations of the second (`hIb'`, from the typing of the parts). -/
theorem Record.entInvPort_mtensor {i o a b : ℕ} (hw : WrapNodeAt Cat K r i o)
    (he : r.exprs[i]? = some (.mtensor a b))
    (hIa : 𝐄𝐏 a (Record.childOff Cat K r i [Step.tens_l] o)) (hIb : 𝐄𝐏 b (Record.childOff Cat K r i [Step.tens_r] o))
    (hIb' : ∀ Pth t, Record.DLinkPort Cat K r leg cands ext Δr b (Record.childOff Cat K r i [Step.tens_r] o) Pth t →
      𝐎 (Record.xAt Cat K r b) = 𝐎 (flatten Cat r.program t)) :
    𝐄𝐏 i o := by
  intro iT vbT lT hT Pth t hlink iD vbD lD hD hl
  obtain ⟨ha, hb, hx⟩ := Record.xAt_mtensor hw he
  obtain ⟨ta, tb, rfl, hla, hlb⟩ := Record.dLinkPort_mtensor he ha hb hlink
  have hsub : compressedSub (𝐜𝐃) Pth = some (flatten Cat r.program (.tensor ta tb)) :=
    compressedSub_flatten (Cat := Cat) (ws := r.program) (KeptAt.sub hlink.2.1)
  have hbL : compressedBase (𝐜𝐃) (Pth ++ [Step.tens_l]) 0 = compressedBase (𝐜𝐃) Pth 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsub]; simp [compressedBase, flatten]
  have hbR : compressedBase (𝐜𝐃) (Pth ++ [Step.tens_r]) 0 =
      compressedBase (𝐜𝐃) Pth 0 + leafCount (flatten Cat r.program ta) := by
    rw [compressedBase_append_of _ _ _ _ _ hsub]; simp [compressedBase, flatten]
  have hoL := Record.childOff_tens_l (o := o) hx
  have hoR := Record.childOff_tens_r (o := o) hx
  rw [hx] at hT
  change PosAtL 𝐎 1 (𝐜𝐃) (.tensor (flatten Cat r.program ta) (flatten Cat r.program tb)) _ iD vbD lD at hD
  have hB := hIb _ _ _ (hoR ▸ hT.tens_r) _ _ hlb _ _ _ (hbR ▸ hD.tens_r) hl
  have hB' := hIb' _ _ hlb
  rw [hoR] at hB
  have hlA : permLift (𝐎 (Record.xAt Cat K r b)) lT = permLift (𝐎 (flatten Cat r.program tb)) lD := by
    rw [hB', hl]
  have hA := hIa _ _ _ (hoL ▸ hT.tens_l) _ _ hla _ _ _ (hbL ▸ hD.tens_l) hlA
  rw [hoL] at hA
  rw [hx]
  exact Record.entSim_tensor hA hB

end Steps

end SymPlGH.Paper.Section14Record
