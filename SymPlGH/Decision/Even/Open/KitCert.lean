module

public import SymPlGH.Decision.Even.Open.KitLaws
public import SymPlGH.Decision.Even.CertComplComp

/-!
# The kit of the open reduction at a certificate

Theorem 42.1 (the four groups of checks) read as the data of the open reduction: the colours of the
strands are those of the mark leg (`lay.P`), the old letters are the table letters with the dimensions of the roles,
the passages of the two strands are the passage blocks of the roles, the decoders of a shore are the decoders of the
roles on that shore, and the hosts are those of the Hadamard slot (`kitOf`). At a passing certificate the laws of the
kit hold (`kitLaws_of_cert`); the source-1 cube of every word comes from the source-1 cubes of the table letters in
both
orientations (`BaseLaws.cubeOne`), composed along the word (`kitCube_of_one`, Lemma 14.7: the cube equations
concatenate).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-- **The decoders of a shore**: the indices of the decoders of the roles on that shore. -/
def decsOf (R : Cert.EvenRoles) (sh : Bool) : List ℕ :=
  (List.range R.decoders.length).filter fun d => (R.decoders.getD d default).2.1 = sh

/-- The column of a decoder of the roles, read on the flat index of its input. -/
def decCol (s : Shape) (lay : EvenLayout) (A : ℕ → FM) (R : Cert.EvenRoles) (d p : ℕ) (z : List ℕ) : ℂ :=
  (evenAug s lay).mat A (R.decoders.getD d default).2.2.2 p
    (Cert.flatOf (Cert.dimsOf R.dim (R.decoders.getD d default).2.2.1) z)

/-- **The kit of a certificate**: `lay.P` colours, the dimensions of the roles, the passage blocks of the roles, the
decoders of the roles on each shore (their words and their columns read on the flat index of the input; zero for an
index that is not a decoder of the shore), and the Hadamard slot. -/
def kitOf (s : Shape) (lay : EvenLayout) (A : ℕ → FM) (R : Cert.EvenRoles) : OpenKit where
  q := lay.P
  dim := R.dim
  pass := Cert.passR s lay A R
  decWord _ d := (R.decoders.getD d default).2.2.1
  decEntry sh d := if d ∈ decsOf R sh then decCol s lay A R d else fun _ _ => 0
  H := Cert.hadOf lay.P ((evenAug s lay).mat A R.hslot)

/-- For a listed decoder of a shore, the kit decoder entry is its decoder column. -/
theorem decEntry_of_mem {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : Cert.EvenRoles} {sh : Bool} {d : ℕ}
    (hd : d ∈ decsOf R sh) : (kitOf s lay A R).decEntry sh d = decCol s lay A R d := by
  show (if d ∈ decsOf R sh then decCol s lay A R d else fun _ _ => 0) = _
  simp only [hd, ↓reduceIte]

/-- For an unlisted decoder, the kit decoder entry is zero. -/
theorem decEntry_of_not_mem {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : Cert.EvenRoles} {sh : Bool} {d : ℕ}
    (hd : d ∉ decsOf R sh) : (kitOf s lay A R).decEntry sh d = fun _ _ => 0 := by
  show (if d ∈ decsOf R sh then decCol s lay A R d else fun _ _ => 0) = _
  simp only [hd, ↓reduceIte]

/-- Every listed decoder of a shore is in range and sits on that shore. -/
theorem mem_decsOf {R : Cert.EvenRoles} {sh : Bool} {d : ℕ} (h : d ∈ decsOf R sh) :
    d < R.decoders.length ∧ (R.decoders.getD d default).2.1 = sh := by
  simp only [decsOf, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact h

/-- The in-range lookup of a decoder is a listed decoder. -/
theorem decoder_mem {R : Cert.EvenRoles} {d : ℕ} (hd : d < R.decoders.length) :
    R.decoders.getD d default ∈ R.decoders := by
  rw [List.getD_eq_getElem _ _ hd]; exact List.getElem_mem hd

section Laws

open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-- **The roles of a passing certificate are well formed** (`rolesOK`). -/
theorem rolesOK_of_moreT {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM}
    (hv : Cert.evenValid Cert.moreT c cc s = true) (hex : (evenAug s (Cert.layOf s)).Extra A) :
    Cert.rolesOK s (Cert.layOf s) (Cert.rolesOf s) = true := by
  have hm := Cert.evenValid_moreC_of_moreT hv
  have hx : ∀ e ∈ s.extra, Cert.PairAt ((evenAug s (Cert.layOf s)).mat A) (evenAug s (Cert.layOf s)).rows
      (evenAug s (Cert.layOf s)).cols e := fun e he =>
    hex e (by rw [Cert.evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  have hmo : ∀ e ∈ Cert.moreOf c cc s (Cert.layOf s), e ∈ s.extra := fun e he =>
    hm e (Cert.moreE_sub_moreC (List.mem_append_left _ (List.mem_append_left _ he)))
  by_contra hok
  have hb : Cert.badId ∈ s.extra := hmo Cert.badId (by simp [Cert.moreOf, hok])
  obtain ⟨r, c', F, G, h1, -⟩ := hx Cert.badId hb
  simp [Cert.badId, mres, mstep] at h1

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : Cert.EvenRoles}

/-- A passing role check has a positive period `P`. -/
theorem rolesOK_pos (hok : Cert.rolesOK s lay R = true) : 0 < lay.P := by
  simp only [Cert.rolesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1.1.1.1

/-- Under a passing role check, every letter of a decoder word is a role letter. -/
theorem rolesOK_decLetters (hok : Cert.rolesOK s lay R = true) :
    ∀ D ∈ R.decoders, ∀ a ∈ D.2.2.1, a.1 < R.letters.length := by
  simp only [Cert.rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  exact fun D hD a ha => (hok.2 D hD).2 a ha

/-- **The source-1 cube of every word** (for Theorem 42.1: the cube equations concatenate along a word), from the
source-1 cube of every
table letter in both orientations. -/
theorem kitCube_of_one (hR : Cert.RoleLaws s lay A R)
    (hone : ∀ a : Letter, a.1 < R.letters.length → LetterCube R.dim lay.P (Cert.passR s lay A R false)
      (Cert.passR s lay A R true) a (Cert.sigmaR s lay A R 1) (Cert.sigmaR s lay A R 1)) :
    ∀ W : Word, (∀ x ∈ W, x.1 ∈ List.range R.letters.length) →
      WordCube (kitOf s lay A R).dim (kitOf s lay A R).q ((kitOf s lay A R).pass false)
        ((kitOf s lay A R).pass true) W (sOne (kitOf s lay A R).H) (sOne (kitOf s lay A R).H) := by
  -- the crossing at the source `1` is the crossing of the Hadamard slot on the colours
  have hsig : ∀ W : Word, WordCube R.dim lay.P (Cert.passR s lay A R false) (Cert.passR s lay A R true) W
      (Cert.sigmaR s lay A R 1) (Cert.sigmaR s lay A R 1) →
      WordCube R.dim lay.P (Cert.passR s lay A R false) (Cert.passR s lay A R true) W
        (sOne (Cert.hadOf lay.P ((evenAug s lay).mat A R.hslot)))
        (sOne (Cert.hadOf lay.P ((evenAug s lay).mat A R.hslot))) := by
    intro W h y x z w t u vt vu
    have e := h y x z w t u vt vu
    simp only [sOne]
    conv_lhs => rw [Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => by
      rw [← hR.cross f c y x f.isLt c.isLt y.isLt x.isLt]]
    conv_rhs => rw [Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => by
      rw [← hR.cross z w v k z.isLt w.isLt v.isLt k.isLt]]
    exact e
  intro W hW
  refine hsig W ?_
  induction W with
  | nil => exact wordCube_nil _ _ _
  | cons a W ih =>
    exact WordCube.cons (hone a (List.mem_range.1 (hW a List.mem_cons_self)))
      (ih fun x hx => hW x (List.mem_cons_of_mem a hx))

/-- **The laws of the kit at a certificate** (Theorem 42.1): from the laws of the roles and the well-formed roles,
the source cube of the words given. -/
theorem kitLaws_of_roles (hR : Cert.RoleLaws s lay A R) (hok : Cert.rolesOK s lay R = true)
    (hcube : ∀ W : Word, (∀ x ∈ W, x.1 ∈ List.range R.letters.length) →
      WordCube (kitOf s lay A R).dim (kitOf s lay A R).q ((kitOf s lay A R).pass false)
        ((kitOf s lay A R).pass true) W (sOne (kitOf s lay A R).H) (sOne (kitOf s lay A R).H)) :
    KitLaws (kitOf s lay A R) (List.range R.letters.length) (decsOf R) where
  hadamard := hR.hadamard
  q_ne := Nat.cast_ne_zero.2 (rolesOK_pos hok).ne'
  magic sh := hR.magic sh
  mate sh x hx j i a b := hR.mate sh x (List.mem_range.1 hx) j i a b
  decLetters sh d hd x hx := List.mem_range.2 (rolesOK_decLetters hok _ (decoder_mem (mem_decsOf hd).1) x hx)
  decOwn sh d hd := by
    obtain ⟨hdl, hsh⟩ := mem_decsOf hd
    rw [decEntry_of_mem hd]
    intro i j hi hj y hy
    have := hR.own _ (decoder_mem hdl) i j hi hj y hy
    rw [hsh] at this
    exact this
  decOppL d hd := by
    obtain ⟨hdl, hsh⟩ := mem_decsOf hd
    rw [decEntry_of_mem hd]
    intro y f c hy hf hc z hz
    exact hR.oppL _ (decoder_mem hdl) hsh y f c hy hf hc z hz
  decOppR d hd := by
    obtain ⟨hdl, hsh⟩ := mem_decsOf hd
    rw [decEntry_of_mem hd]
    intro x f c hx hf hc w hw
    exact hR.oppR _ (decoder_mem hdl) hsh x f c hx hf hc w hw
  cube := hcube

/-- **The laws of the kit at a passing certificate** (Theorem 42.1). -/
theorem kitLaws_of_cert {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}
    (hv : Cert.evenValid Cert.moreT c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) :
    KitLaws (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
      (decsOf (Cert.rolesOf s)) :=
  kitLaws_of_roles (Cert.roleLaws_of_moreT hv hlits hex) (rolesOK_of_moreT hv hex)
    (kitCube_of_one (Cert.roleLaws_of_moreT hv hlits hex) (Cert.baseLaws_of_moreT hv hlits hex).cubeOne)

end Laws

end SymPlGH.Decision.Even.Open
