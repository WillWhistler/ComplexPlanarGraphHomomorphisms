module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompareExprs

/-!
# The comparison values of the layer caps as fibre readings

Lemma 17.26 (the partial trace `M_z(u,v) = Σ_{l,r} t(l,u,r) conj(t(l,v,r))` over the
outer words), Lemmas 17.24 and 12.8.

* The reflected atoms are in ribbon form with the mirrored programs (`atomForm_matR`).
* **Two copies of the atoms** (`AtomRel.copies`, `AtomFrames.copies`): at tuples of `n + n` tags, the copy `b`
  of an atom reads the half `b` of the tuple (`halfTuple`).
* **The four-copy expression** (`cmpE`) of a state `P` on the word `l u r`: `P` at the first half; the rotation of
  `P` at the second half by `l`, beside the legs of `l`; the reflection of the rotation of `P` at the second half
  by `l u`, beside the legs of `l u`; the reflection of `P` at the first half. Its strand program is the comparison
  program on the block of the legs of `u` (`flatten_cmpE`), so the comparison value is a fibre reading
  (`compare_mem_frames`).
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

/-! ## Reflected atoms in ribbon form -/

section Form

variable {n : ℕ} {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (σ : K →+* K)
  {s : Fin n → ℕ} {A : Type} {inp out : A → List (Fin n)}

end Form

/-! ## Two copies -/

/-- The half `b` of a tuple of `n + n` tags: the first half for `false`, the second for `true`. -/
def halfTuple {n d : ℕ} : Bool → (Fin (n + n) → Fin d) → Fin n → Fin d
  | false, u => fun i => u (Fin.castAdd n i)
  | true, u => fun i => u (Fin.natAdd n i)

/-- The entries of a doubled tuple in one half. -/
theorem getD_ofFn_half {n d : ℕ} [NeZero d] (b : Bool) (u : Fin (n + n) → Fin d) {r : ℕ} (hr : r < n) :
    (List.ofFn u).getD ((if b then n else 0) + r) 0 = (List.ofFn (halfTuple b u)).getD r 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; cases b <;> simp <;> omega),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hr), List.getElem_ofFn, List.getElem_ofFn]
  cases b <;> first | rfl | (simp only [halfTuple]; congr 1; ext; simp)

section Fibre

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι}
  {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- The tag point read at positions in one half of a doubled configuration. -/
theorem tagPointAt_half {k : ℕ} (b : Bool) (u : Fin (k + k) → Fin d) {m : ℕ} (pos : Fin m → ℕ)
    (hpos : ∀ i, pos i < k) :
    tagPointAt ι e u (fun i => (if b then k else 0) + pos i) = tagPointAt ι e (halfTuple b u) pos := by
  unfold tagPointAt
  congr 1
  funext i
  rw [getD_ofFn_half b u (hpos i)]

/-- **Frames of two copies of the atoms** at tuples of `k + k` tags, the copy `b` reading the half `b`. -/
def AtomRel.copies {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a))
      (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (R : AtomRel Φ C σ' P κ e s S k M W) :
    AtomRel Φ C σ' P κ e s (inp := fun x : Bool × A => inp x.2) (out := fun x => out x.2) {x | x.2 ∈ S} (k + k)
      (fun u x => M (halfTuple x.1 u) x.2) W where
  legs x := R.legs x.2
  idx x i := (if x.1 then k else 0) + R.idx x.2 i
  idx_lt x hx i := by
    have := R.idx_lt x.2 hx i
    cases x.1 <;> simp <;> omega
  Ψ x := R.Ψ x.2
  G x := R.G x.2
  G_real x := R.G_real x.2
  dec x := R.dec x.2
  blk u x := R.blk (halfTuple x.1 u) x.2
  rel u x hx := R.rel _ x.2 hx
  ends u x hx := R.ends _ x.2 hx
  fibre u x hx p q h0 h1 := by
    rw [R.fibre _ x.2 hx p q h0 h1]
    have ht := tagPointAt_half (ι := ι) (e := e) x.1 u (R.idx x.2) (R.idx_lt x.2 hx)
    unfold fibreBlkΨ
    beta_reduce
    rw [ht]

/-- **Frames with reflections of two copies of the atoms.** -/
def AtomFrames.copies {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a))
      (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (F : AtomFrames Φ C σ' P κ e s σ S k M W) :
    AtomFrames Φ C σ' P κ e s σ (inp := fun x : Bool × A => inp x.2) (out := fun x => out x.2) {x | x.2 ∈ S}
      (k + k) (fun u x => M (halfTuple x.1 u) x.2) W where
  toAtomRel := F.toAtomRel.copies
  blkR u x := F.blkR (halfTuple x.1 u) x.2
  relR u x hx := F.relR _ x.2 hx
  endsR u x hx := F.endsR _ x.2 hx
  fibreR u x hx q p h0 h1 := by
    rw [F.fibreR _ x.2 hx q p h0 h1]
    have ht := tagPointAt_half (ι := ι) (e := e) x.1 u (F.idx x.2) (F.idx_lt x.2 hx)
    unfold fibreBlkΨ
    dsimp only [AtomRel.copies]
    rw [ht]

end Fibre

/-! ## The four-copy expression -/

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)

/-- The copies of the atoms of the bent layers. -/
abbrev CmpAtom (T : TypedRecordTables L) (N : ℕ) : Type := Bool × BentAtom T N

/-- The input words of the copies. -/
abbrev inpC : CmpAtom T N → List (Fin T.letters) := fun x => inpB x.2

/-- The output words of the copies. -/
abbrev outC : CmpAtom T N → List (Fin T.letters) := fun x => outB ρ x.2

/-- The cup of a letter in the second copy. -/
abbrev cmpCup (x : CompiledLetter N) : CmpAtom T N := (true, Sum.inr x)

/-- **The four-copy expression of a state on the word `l u r`** (Lemma 17.26; Lemma 12.8): the state at the
first half; the rotation by `l` of the state at the second half, beside the legs of `l`; the reflection of the
rotation by `l u` of the state at the second half, beside the legs of `l u`; the reflection of the state at the first
half. -/
def cmpE (l u r : List (CompiledLetter N))
    (P : PExpr (BentAtom T N) inpB (outB ρ) [] ((l ++ u ++ r).map ρ.letter)) :
    PExpr (CmpAtom T N ⊕ CmpAtom T N) (inpR inpC (outC ρ)) (outR inpC (outC ρ)) [] [] :=
  .comp (.comp (.comp (PExpr.embedR (PExpr.copyAt false P))
      (castP (u := l.map ρ.letter ++ ([] ++ (u.map ρ.letter ++ r.map ρ.letter)))
        (u' := (l ++ u ++ r).map ρ.letter)
        (v := l.map ρ.letter ++ (((u.map ρ.letter ++ r.map ρ.letter) ++ l.map ρ.letter) ++
          (u.map ρ.letter ++ r.map ρ.letter)))
        (v' := l.map ρ.letter ++ (((u.map ρ.letter ++ r.map ρ.letter) ++ l.map ρ.letter) ++
          (u.map ρ.letter ++ r.map ρ.letter))) (by simp) rfl
        (.tensor (.id (l.map ρ.letter))
          (.tensor (rotWordE ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) l
              (castP rfl (by simp) (PExpr.embedR (PExpr.copyAt true P))))
            (.id (u.map ρ.letter ++ r.map ρ.letter))))))
      (castP (u := (l ++ u).map ρ.letter ++ ((r.map ρ.letter ++ (l ++ u).map ρ.letter) ++ r.map ρ.letter))
        (u' := l.map ρ.letter ++ (((u.map ρ.letter ++ r.map ρ.letter) ++ l.map ρ.letter) ++
          (u.map ρ.letter ++ r.map ρ.letter)))
        (v := (l ++ u).map ρ.letter ++ ([] ++ r.map ρ.letter)) (v' := (l ++ u ++ r).map ρ.letter) (by simp) (by simp)
        (.tensor (.id ((l ++ u).map ρ.letter))
          (.tensor (PExpr.flipR (rotWordE ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) (l ++ u)
              (castP rfl (by simp) (PExpr.embedR (PExpr.copyAt true P)))))
            (.id (r.map ρ.letter))))))
    (PExpr.flipR (PExpr.embedR (PExpr.copyAt false P)))

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ) (σ : K →+* K)

/-- The atoms of the comparison expression are those of the two copies and the cups. -/
theorem atoms_cmpE (l u r : List (CompiledLetter N))
    (P : PExpr (BentAtom T N) inpB (outB ρ) [] ((l ++ u ++ r).map ρ.letter)) :
    ∀ y ∈ PExpr.atoms (cmpE ρ l u r P), ∃ c : CmpAtom T N, (y = Sum.inl c ∨ y = Sum.inr c) ∧
      (c.2 ∈ PExpr.atoms P ∨ ∃ x, c.2 = Sum.inr x) := by
  have hE : ∀ (b : Bool) {w : List (Fin T.letters)} (h : (l ++ u ++ r).map ρ.letter = w),
      ∀ y ∈ PExpr.atoms (castP rfl h (PExpr.embedR (PExpr.copyAt b P))), ∃ c : CmpAtom T N,
        y = Sum.inl c ∧ c.2 ∈ PExpr.atoms P := by
    intro b w h y hy
    rw [atoms_castP, atoms_embedR, List.mem_map] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    rw [atoms_copyAt, List.mem_map] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    exact ⟨(b, a), rfl, ha⟩
  have hRot : ∀ (l' : List (CompiledLetter N)) {w : List (Fin T.letters)} (h : (l ++ u ++ r).map ρ.letter = l'.map ρ.letter ++ w),
      ∀ y ∈ PExpr.atoms (rotWordE ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) l'
        (castP rfl h (PExpr.embedR (PExpr.copyAt true P)))), ∃ c : CmpAtom T N, (y = Sum.inl c ∨ y = Sum.inr c) ∧
          (c.2 ∈ PExpr.atoms P ∨ ∃ x, c.2 = Sum.inr x) := by
    intro l' w h y hy
    rcases atoms_rotWordE ρ.letter cmpCup (fun _ => rfl) (fun _ => rfl) l' _ y hy with hy | ⟨x, rfl | rfl⟩
    · obtain ⟨c, rfl, hc⟩ := hE true h y hy
      exact ⟨c, Or.inl rfl, Or.inl hc⟩
    · exact ⟨cmpCup x, Or.inl rfl, Or.inr ⟨x, rfl⟩⟩
    · exact ⟨cmpCup x, Or.inr rfl, Or.inr ⟨x, rfl⟩⟩
  have hswap : ∀ c : CmpAtom T N, swapR (Sum.inl c) = Sum.inr c ∧ swapR (Sum.inr c) = Sum.inl c :=
    fun c => ⟨rfl, rfl⟩
  intro y hy
  simp only [cmpE, PExpr.atoms, atoms_castP, List.mem_append, List.nil_append, List.append_nil] at hy
  rcases hy with ((hy | hy) | hy) | hy
  · rw [atoms_embedR, List.mem_map] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    rw [atoms_copyAt, List.mem_map] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    exact ⟨(false, a), Or.inl rfl, Or.inl ha⟩
  · exact hRot l _ y hy
  · obtain ⟨z, hz, rfl⟩ := atoms_flipR _ y hy
    obtain ⟨c, hc | hc, h2⟩ := hRot (l ++ u) _ z hz <;> subst hc
    · exact ⟨c, Or.inr rfl, h2⟩
    · exact ⟨c, Or.inl rfl, h2⟩
  · obtain ⟨z, hz, rfl⟩ := atoms_flipR _ y hy
    rw [atoms_embedR, List.mem_map] at hz
    obtain ⟨c, hc, rfl⟩ := hz
    rw [atoms_copyAt, List.mem_map] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    exact ⟨(false, a), Or.inr rfl, Or.inl ha⟩

section Fibre

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (cfg : ConfigRule N W) {m R : ℕ} [NeZero R] (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {d : ℕ} [NeZero d] (κ : L.K →+* ℂ)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config d → Fin m × ZMod 2) (par : Fin sd → ZMod 2) (σL : L.K →+* L.K)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  (σ' : Fin T.letters → ι) (e : Fin d ≃ Fin Dp)

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
