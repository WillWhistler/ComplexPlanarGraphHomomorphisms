module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLaw
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayers

/-!
# The law of the configurations with the plain roles read at their tags

See Lemma 17.27. A collected block reads the last reader of its sort wire (`stdConfig`),
and it is read on the strands at the transition of that reader. So its law prescribes the step of its sort letter, on
the input and on the output, by the transition of the first tag of its configuration (`roleTagsP`), as the guarded
roles prescribe theirs and the lines step by their steps; the root and the line swaps prescribe nothing
more. The law of the atoms with these constraints (`fibreLawP`) is the law of the
configurations at every atom that is not a plain role (`fibreLawP_eq_fibreLaw`). At a plain role every letter has a
prescribed step, so an admissible pair of label paths is determined by one label of its input path
(`admP_plain_eq`): at a bent plain layer exactly one inner path is accepted.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace LabelProp

section Steps

variable {Gl : Type} [_root_.Group Gl] {Λ : Type} [MulAction Gl Λ]

/-- **Paths with the same first label and every step prescribed are equal.** -/
theorem steps_unique_start : ∀ (cs : List (Option Gl)) (g g' : ℕ → Λ), (∀ c ∈ cs, c.isSome) →
    StepsOK cs g → StepsOK cs g' → g 0 = g' 0 → ∀ i ≤ cs.length, g i = g' i
  | [], _, _, _, _, _, h0, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact h0
  | c :: cs, g, g', hs, ⟨h1, h2⟩, ⟨h1', h2'⟩, h0, i, hi => by
    obtain ⟨h, rfl⟩ := Option.isSome_iff_exists.mp (hs c List.mem_cons_self)
    have e1 : g 1 = g' 1 := by rw [h1 h rfl, h1' h rfl, h0]
    have ih := steps_unique_start cs (fun i => g (i + 1)) (fun i => g' (i + 1))
      (fun c hc => hs c (List.mem_cons_of_mem _ hc)) h2 h2' e1
    rcases i with _ | i
    · exact h0
    · exact ih i (by simpa using hi)

end Steps

end LabelProp

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

variable {Gl : Type} [_root_.Group Gl] {N : ℕ} {W : Type} (lineR : LineLetter N → Gl)

/-- The roles that keep the transition of their sort wire: the collected blocks. -/
def keepsTag : CompiledRole N W → Bool
  | .block _ => true
  | _ => false

/-- Non-plain roles do not keep the tag. -/
theorem keepsTag_of_not_plain {k : CompiledRole N W} (hk : isPlain k = false) : keepsTag k = false := by
  cases k <;> simp_all [isPlain, keepsTag]

variable {D : ℕ} [NeZero D] (tagTr : Fin D → Gl) (words : W → List (LineLetter N))

/-- **The transitions of the tags of a configuration, for a role**, the sort letter of a collected block stepping by
the first tag on the input and on the output. -/
def roleTagsP (k : CompiledRole N W) (τ : Config D) : List Gl :=
  if isGuardedRole k then [tagTr τ.1, tagTr τ.2.1, tagTr τ.2.2]
  else if keepsTag k then [tagTr τ.1, tagTr τ.1] else []

/-- **The constraints of a role**, the plain roles read at their tags. -/
def roleCsP (k : CompiledRole N W) (τ : Config D) : List (Option Gl) × List (Option Gl) :=
  ((wordCs lineR (roleTagsP tagTr k τ) k.input).1,
    (wordCs lineR (wordCs lineR (roleTagsP tagTr k τ) k.input).2 (k.output words)).1)

/-- The plain tag steps of a non-plain role are its tag steps. -/
theorem roleTagsP_of_not_plain {k : CompiledRole N W} (hk : isPlain k = false) (τ : Config D) :
    roleTagsP tagTr k τ = roleTags tagTr k τ := by
  simp [roleTagsP, roleTags, keepsTag_of_not_plain hk]

/-- The plain configuration steps of a non-plain role are its configuration steps. -/
theorem roleCsP_of_not_plain {k : CompiledRole N W} (hk : isPlain k = false) (τ : Config D) :
    roleCsP lineR tagTr words k τ = roleCs lineR tagTr words k τ := by
  simp [roleCsP, roleCs, roleTagsP_of_not_plain tagTr hk]

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (zz : List (Fin D) × List (Fin D))

/-- **The constraints of an atom**, the plain roles read at their tags. -/
def atomCsP (a : RefAtom (withReaders T.signature)) : List (Option Gl) × List (Option Gl) :=
  Fin.addCases (motive := fun _ => List (Option Gl) × List (Option Gl))
    (fun c => roleCsP lineR tagTr ρ.words (roleOf c) (refConfig zz a.2))
    (fun x => readerCs tagTr ρ x (refConfig zz a.2)) a.1

/-- The plain configuration steps of a coupon atom are those of its role. -/
theorem atomCsP_coupon (c : Fin T.signature.coupons) (r : TagRefs) :
    atomCsP lineR tagTr ρ roleOf zz (Fin.castAdd T.letters c, r) =
      roleCsP lineR tagTr ρ.words (roleOf c) (refConfig zz r) := by
  simp [atomCsP]

/-- The plain configuration steps of a reader atom. -/
theorem atomCsP_reader (x : Fin T.letters) (r : TagRefs) :
    atomCsP lineR tagTr ρ roleOf zz (Fin.natAdd T.signature.coupons x, r) = readerCs tagTr ρ x (refConfig zz r) := by
  simp [atomCsP]

/-- An atom that is not the coupon of a plain role. -/
def NotPlainAtom (a : RefAtom (withReaders T.signature)) : Prop :=
  ∀ c : Fin T.signature.coupons, a.1 = Fin.castAdd T.letters c → isPlain (roleOf c) = false

/-- For non-plain atoms, the plain configuration steps are the configuration steps. -/
theorem atomCsP_eq_atomCs (a : RefAtom (withReaders T.signature)) (ha : NotPlainAtom roleOf a) :
    atomCsP lineR tagTr ρ roleOf zz a = atomCs lineR tagTr ρ roleOf zz a := by
  obtain ⟨i, r⟩ := a
  induction i using Fin.addCases with
  | left c =>
    rw [atomCsP_coupon, atomCs_coupon, roleCsP_of_not_plain lineR tagTr ρ.words (ha c rfl)]
  | right x => rw [atomCsP_reader, atomCs_reader]

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀]

/-- **The admissible pairs of label paths of an atom**, the plain roles read at their tags. -/
def AdmP (a : RefAtom (withReaders T.signature)) (p : Path J₀ ((withReaders T.signature).input a.1))
    (q : Path J₀ ((withReaders T.signature).output a.1)) : Prop :=
  q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) ∧ StepsOK (atomCsP lineR tagTr ρ roleOf zz a).1 (lab p) ∧
    StepsOK (atomCsP lineR tagTr ρ roleOf zz a).2 (lab q)

open Classical in
/-- **The law of the configurations, the plain roles read at their tags.** -/
def fibreLawP (a : RefAtom (withReaders T.signature)) (p : Path J₀ ((withReaders T.signature).input a.1)) :
    Option (Path J₀ ((withReaders T.signature).output a.1)) :=
  if h : ∃ q, AdmP lineR tagTr ρ roleOf zz a p q then some h.choose else none

/-- Paths satisfying the plain fibre law are admissible. -/
theorem fibreLawP_adm {a : RefAtom (withReaders T.signature)} {p : Path J₀ ((withReaders T.signature).input a.1)}
    {q : Path J₀ ((withReaders T.signature).output a.1)} (h : fibreLawP lineR tagTr ρ roleOf zz a p = some q) :
    AdmP lineR tagTr ρ roleOf zz a p q := by
  classical
  unfold fibreLawP at h
  split_ifs at h with he
  cases h
  exact he.choose_spec

/-- **The law keeps the end labels.** -/
theorem fibreLawP_keeps_ends (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1))
    (h : fibreLawP lineR tagTr ρ roleOf zz a p = some q) : q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) :=
  ⟨(fibreLawP_adm lineR tagTr ρ roleOf zz h).1, (fibreLawP_adm lineR tagTr ρ roleOf zz h).2.1⟩

/-- Away from the plain roles the admissible pairs are those of the law of the configurations. -/
theorem admP_eq_adm (a : RefAtom (withReaders T.signature)) (ha : NotPlainAtom roleOf a) :
    AdmP lineR tagTr ρ roleOf zz (J₀ := J₀) a = Adm lineR tagTr ρ roleOf zz a := by
  funext p q
  simp only [AdmP, Adm, atomCsP_eq_atomCs lineR tagTr ρ roleOf zz a ha]

/-- **Away from the plain roles the law is the law of the configurations.** -/
theorem fibreLawP_eq_fibreLaw (a : RefAtom (withReaders T.signature)) (ha : NotPlainAtom roleOf a) :
    fibreLawP lineR tagTr ρ roleOf zz (J₀ := J₀) a = fibreLaw lineR tagTr ρ roleOf zz a := by
  unfold fibreLawP fibreLaw
  rw [admP_eq_adm lineR tagTr ρ roleOf zz a ha]

/-! ## At a plain role every step is prescribed -/

/-- **Every letter of a plain role has a prescribed step**, on the input and on the output. -/
theorem roleCsP_plain_isSome {k : CompiledRole N W} (hk : isPlain k = true) (τ : Config D) :
    (∀ c ∈ (roleCsP lineR tagTr words k τ).1, c.isSome) ∧ ∀ c ∈ (roleCsP lineR tagTr words k τ).2, c.isSome := by
  cases k with
  | swap ℓ ℓ' =>
    simp [roleCsP, roleTagsP, isGuardedRole, keepsTag, wordCs, CompiledRole.input, CompiledRole.output,
      CompiledLetter.ofLine]
  | block w =>
    have e : roleTagsP tagTr (.block w : CompiledRole N W) τ = [tagTr τ.1, tagTr τ.1] := by
      simp [roleTagsP, isGuardedRole, keepsTag]
    have e2 : wordCs lineR [tagTr τ.1, tagTr τ.1] [CompiledLetter.even] = ([some (tagTr τ.1)], [tagTr τ.1]) := by
      simp [wordCs]
    simp only [roleCsP, e, CompiledRole.input, CompiledRole.output, e2]
    refine ⟨by simp, ?_⟩
    intro c hc
    have hw : ∀ (ts : List Gl) (ls : List (LineLetter N)),
        (wordCs lineR ts (ls.map CompiledLetter.ofLine ++ [CompiledLetter.even])).1 =
          ls.map (fun ℓ => some (lineR ℓ)) ++ [ts.head?] := by
      intro ts ls
      induction ls with
      | nil => simp [wordCs]
      | cons ℓ ls ih => simp [wordCs, CompiledLetter.ofLine, ih]
    rw [hw] at hc
    simp only [List.mem_append, List.mem_map, List.mem_singleton, List.head?_cons] at hc
    rcases hc with ⟨ℓ, -, rfl⟩ | rfl <;> rfl
  | _ => simp [isPlain] at hk

/-- **An admissible pair of label paths at a plain role is determined by the first label of its input path**: every
step is prescribed, so the input path follows from its first label, and the output path from the end labels. -/
theorem admP_plain_eq (hinj : ∀ k, roleOf (ρ.coupon k) = k) {k : CompiledRole N W} (hk : isPlain k = true)
    (refs : TagRefs)
    {p p' : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))}
    {q q' : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))}
    (h : AdmP lineR tagTr ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon k), refs) p q)
    (h' : AdmP lineR tagTr ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon k), refs) p' q') (h0 : p 0 = p' 0) :
    p = p' ∧ q = q' := by
  obtain ⟨hq0, -, hp, hq⟩ := h
  obtain ⟨hq0', -, hp', hq'⟩ := h'
  rw [atomCsP_coupon, hinj] at hp hq hp' hq'
  obtain ⟨hsi, hso⟩ := roleCsP_plain_isSome lineR tagTr ρ.words hk (refConfig zz refs)
  have hli : (roleCsP lineR tagTr ρ.words k (refConfig zz refs)).1.length =
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length := by
    rw [withReaders_input_coupon, ρ.input_eq, List.length_map]
    exact wordCs_length lineR _ _
  have hlo : (roleCsP lineR tagTr ρ.words k (refConfig zz refs)).2.length =
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length := by
    rw [withReaders_output_coupon, ρ.output_eq, List.length_map]
    exact wordCs_length lineR _ _
  have ep : p = p' := path_eq_of_lab_le fun i hi =>
    steps_unique_start _ (lab p) (lab p') hsi hp hp' (by rw [lab_zero, lab_zero, h0]) i (hli ▸ hi)
  refine ⟨ep, path_eq_of_lab_le fun i hi =>
    steps_unique_start _ (lab q) (lab q') hso hq hq' ?_ i (hlo ▸ hi)⟩
  rw [lab_zero, lab_zero, hq0, hq0', ep]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
