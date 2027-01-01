module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardedRefs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFramesEach

/-!
# Frames of the atoms of the compiled expression from frames of its roles and readers

See Lemma 17.27. Frames with reflections of a set of atoms glue from frames of each of its members
(`AtomFrames.ofMem`, through frames of each atom within the set, `AtomFrames.ofEachIn`, and the frames of the empty
set carried by the maps with code legs, `AtomFrames.empty`). The readers of the compiled expression sit on the sort
ports of their groups, so they read sort letters (`compiledOpsS_read_sort`), and every atom of the compiled expression
is the coupon of a role with its references or the reader of a sort letter at its tag; so frames of the role atoms and
of the reader atoms of sort letters give frames of all atoms of the compiled expression (`compiledAtomFrames`), and with
the frames of the letter cups the squared norms and kernels of the layer-cap witness are fibre readings
(`witness_mem_roleFrames`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Glue

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}
  {A : Type} {inp out : A → List (Fin n)} {k : ℕ}
  {M : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a))
    (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
  {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **Frames with reflections of the empty set of atoms**, carried by maps with code legs of all atoms. -/
def AtomFrames.empty (legs : A → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a, PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)
    (G : ∀ a, Mat F.dim (ofList (someL σ') (inp a)) (.tensor (ofList (someL σ') (out a)) (kWord (legs a))))
    (hG : ∀ a, RReal (G a)) (hdec : ∀ a, LegDecomp C (G a) (hG a).mem (Ψ a)) :
    AtomFrames Φ C σ' P κ e s σ (∅ : Set A) k M W where
  legs := legs
  idx := idx
  idx_lt _ ha := absurd ha (Set.notMem_empty _)
  Ψ := Ψ
  G := G
  G_real := hG
  dec := hdec
  blk _ _ _ _ := 0
  rel _ _ ha := absurd ha (Set.notMem_empty _)
  ends _ _ ha := absurd ha (Set.notMem_empty _)
  fibre _ _ ha := absurd ha (Set.notMem_empty _)
  blkR _ _ _ _ := 0
  relR _ _ ha := absurd ha (Set.notMem_empty _)
  endsR _ _ ha := absurd ha (Set.notMem_empty _)
  fibreR _ _ ha := absurd ha (Set.notMem_empty _)

/-- **Frames with reflections of a set of atoms from frames of each atom within it.** -/
def AtomFrames.ofEachIn (S : Set A) (Fa : ∀ a : A, AtomFrames Φ C σ' P κ e s σ ({a} ∩ S) k M W) :
    AtomFrames Φ C σ' P κ e s σ S k M W where
  legs a := (Fa a).legs a
  idx a := (Fa a).idx a
  idx_lt a ha := (Fa a).idx_lt a ⟨rfl, ha⟩
  Ψ a := (Fa a).Ψ a
  G a := (Fa a).G a
  G_real a := (Fa a).G_real a
  dec a := (Fa a).dec a
  blk t a := (Fa a).blk t a
  rel t a ha := (Fa a).rel t a ⟨rfl, ha⟩
  ends t a ha := (Fa a).ends t a ⟨rfl, ha⟩
  fibre t a ha p q h0 h1 := by
    rw [(Fa a).fibre t a ⟨rfl, ha⟩ p q h0 h1]
    exact congrFun (congrFun (fibreBlkΨ_congr_atom Φ (someL σ') a fun _ _ => rfl) p) q
  blkR t a := (Fa a).blkR t a
  relR t a ha := (Fa a).relR t a ⟨rfl, ha⟩
  endsR t a ha := (Fa a).endsR t a ⟨rfl, ha⟩
  fibreR t a ha q p h0 h1 := by
    rw [(Fa a).fibreR t a ⟨rfl, ha⟩ q p h0 h1]
    exact congrFun (congrFun (fibreBlkΨ_congr_atom Φ (someL σ') (inp := out) (out := inp) a fun _ _ => rfl) q) p

open Classical in
/-- **Frames with reflections of a set of atoms from frames of each of its members**, the atoms outside the set
carried by frames of the empty set. -/
def AtomFrames.ofMem (S : Set A) (E : AtomFrames Φ C σ' P κ e s σ (∅ : Set A) k M W)
    (Fa : ∀ a ∈ S, AtomFrames Φ C σ' P κ e s σ {a} k M W) : AtomFrames Φ C σ' P κ e s σ S k M W :=
  AtomFrames.ofEachIn S fun a =>
    if h : a ∈ S then (Fa a h).mono Set.inter_subset_left
    else E.mono fun _ hb => absurd (show a ∈ S from (Set.mem_singleton_iff.1 hb.1) ▸ hb.2) h

end Glue

namespace Ribbon

section Readers

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- Sorted ports are not line letters. -/
theorem sortPorts_not_line {w : List (CompiledLetter N)} {p : ℕ × CompiledLetter N} (hp : p ∈ sortPorts w) :
    ∀ ℓ : LineLetter N, p.2 ≠ CompiledLetter.ofLine ℓ := by
  intro ℓ h
  simp only [sortPorts, List.mem_filterMap] at hp
  obtain ⟨q, -, hq⟩ := hp
  rcases q with ⟨a, i⟩
  cases a <;> simp at hq <;> subst hq <;> simp [CompiledLetter.ofLine] at h

/-- The reads among the layer operations. -/
theorem layerOpsS_reads_mem (pos : ℕ) : ∀ (ps : List (ℕ × CompiledLetter N)) (w : List (CompiledLetter N))
    (rs : List TagRef) (t : ℕ), ∀ r ∈ layerOpsS ρ cfg (ps.map fun p => (⟨pos + p.1, .read p.2⟩ : Layer N W)) w rs t,
      ∃ p ∈ ps, r.2.1 = .read p.2
  | [], _, _, _, r, hr => by simp [layerOpsS] at hr
  | p :: ps, w, rs, t, r, hr => by
    simp only [List.map_cons, layerOpsS, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨p, List.mem_cons_self, rfl⟩
    · obtain ⟨p', hp', h⟩ := layerOpsS_reads_mem pos ps w _ _ r hr
      exact ⟨p', List.mem_cons_of_mem _ hp', h⟩

/-- **The readers of the operations of groups read sort letters.** -/
theorem groupsOps_read_sort : ∀ (groups : List (Group N W)) (w : List (CompiledLetter N)) (rs : List TagRef) (t : ℕ),
    ∀ r ∈ layerOpsS ρ cfg (groups.flatMap (Group.layers ρ.words)) w rs t, ∀ x, r.2.1 = .read x →
      ∀ ℓ : LineLetter N, x ≠ CompiledLetter.ofLine ℓ
  | [], _, _, _, r, hr => by simp [layerOpsS] at hr
  | g :: rest, w, rs, t, r, hr => by
    rw [List.flatMap_cons, layerOpsS_append, List.mem_append] at hr
    rcases hr with hr | hr
    · intro x hx
      cases g with
      | plain pos k' =>
        simp only [Group.layers, layerOpsS, List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        cases hx
      | guarded pos k' =>
        simp only [Group.layers] at hr
        rw [layerOpsS_append, layerOpsS_append, List.mem_append, List.mem_append] at hr
        rcases hr with (hr | hr) | hr
        · obtain ⟨p, hp, h⟩ := layerOpsS_reads_mem ρ cfg pos _ _ _ _ r hr
          rw [hx] at h
          cases h
          exact sortPorts_not_line hp
        · simp only [layerOpsS, List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr
          cases hx
        · obtain ⟨p, hp, h⟩ := layerOpsS_reads_mem ρ cfg pos _ _ _ _ r hr
          rw [hx] at h
          cases h
          exact sortPorts_not_line hp
    · exact groupsOps_read_sort rest _ _ _ r hr

/-- **The readers of the compiled expression read sort letters.** -/
theorem compiledOpsS_read_sort (groups : List (Group N W)) :
    ∀ r ∈ compiledOpsS ρ cfg groups, ∀ x, r.2.1 = .read x → IsSortT ρ (ρ.letter x) := by
  intro r hr x hx ℓ h
  simp only [compiledOpsS, List.mem_cons] at hr
  rcases hr with rfl | hr
  · cases hx
  · exact groupsOps_read_sort ρ cfg groups _ _ _ r hr x hx ℓ (ρ.letter_injective h).symm

end Readers

section Compiled

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin T.letters → ι} {d : ℕ} [NeZero d] {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {σ : Lp.K →+* Lp.K} {kt : ℕ}
  {M : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature),
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) Lp.K}
  {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}

end Compiled

section Witness

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.Geometry

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : ExactFieldPresentation} {Tb : TypedRecordTables L} [NeZero Tb.letters] {N : ℕ} {W : Type}
  (ρ : CompiledRoles Tb N W)
  (hN : 0 < N) (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (D : ℕ) [NeZero D] (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
  {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (fr : Slot N Tb.letters Tb.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) L.K)
  (frR : Slot N Tb.letters Tb.signature.coupons → Fin D → Gl → Matrix (Fin n) (Fin n) L.K)
  (frSh : Slot N Tb.letters Tb.signature.coupons → Config D → ZMod 2)
  (parI : Fin n → ZMod 2) (par : Fin sd → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfr : ∀ sl v v₁ v₂, HomogMat parI (fr sl v v₁ v₂) (frSh sl (v, v₁, v₂)))
  (hfrR : ∀ sl (τ : Config D) h, HomogMat parI (frR sl τ.1 h) (frSh sl τ))
  (plainM : Slot N Tb.letters Tb.signature.coupons → Matrix (Fin sd) (Fin sd) L.K)
  (hplainH : ∀ (sl : Slot N Tb.letters Tb.signature.coupons) (τ : Config D), sl.Plain → HomogMat par (plainM sl) (frSh
      sl τ))
  (σ : L.K →+* L.K) (hσ : ∀ x, L.complexEmbedding (σ x) = star (L.complexEmbedding x))
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  (σ' : Fin Tb.letters → ι) (e : Fin D ≃ Fin Dp)

end Witness

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
