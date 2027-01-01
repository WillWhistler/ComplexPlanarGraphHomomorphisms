module

public import SymPlGH.Decision.Even.Open.EndView
public import SymPlGH.Decision.Even.Contain
public import SymPlGH.Decision.Even.Open.OldCert

@[expose] public section

attribute [local simp] Function.swap

/-!
# The end terms of the open reduction are end terms of the joint frame

Theorem 42.1 (in every region the old content supplies an allowed state `b` on the inputs at that
boundary by planar composition), with the interval calculation taking the adjoint of the row of a
tree. At a certificate, with region maps the readings of generated states (`LGenState`), the conjugate of every
end term of the strand `A_L`, read on the replica colours of the marks, is an end term of the joint frame
(`isEndTerm_of_endTerm`):

* a good tree without marks is read by a tree of layout pieces whose pieces carry the conjugate passage blocks and
  decoder entries (`exists_treeReads` for `viewKit kitL`, the kit of `PcLaws`), a good tree with one mark by a marked
  tree of layout pieces (`exists_mtreeReads`);
* the adjoint of a generated state on the contour word, composed with the generated identification of the interval word
  of the pieces, is a generated map to the unit reading the conjugate region map (`exists_costate`,
  `exists_pairCostate`);
* the sums over the assignments of the intervals are the sums over the assignments of the contour words
  (`sum_eq_sumOver`), and the matrix forms of the end readings are these double sums (`oneTree_entry`,
  `twoTrees_entry`);
* an end term with a tree that is not good has value zero, and the zero table is an end term (`isEndTerm_zero`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)
open scoped Kronecker Matrix

/-! ### Sums over the assignments of a reading -/

/-- **A sum over the assignments of an interval is the sum over the assignments of its word**, when the assignments
are read as valid lists numbered in row-major order. -/
theorem sum_eq_sumOver {Y : Type} [Fintype Y] {dim : ℕ → ℕ} {w : Word} {n : ℕ} (fl : Y → List ℕ) (e : Y ≃ Fin n)
    (hn : n = wordSize dim w) (hv : ∀ y, Valid dim w (fl y)) (he : ∀ y, (e y : ℕ) = wordNum dim w (fl y))
    (F : List ℕ → ℂ) : ∑ y, F (fl y) = sumOver dim w F := by
  subst hn
  have hinv : ∀ l (hl : Valid dim w l), fl (e.symm ⟨wordNum dim w l, wordNum_lt hl⟩) = l := by
    intro l hl
    refine wordNum_inj (hv _) hl ?_
    rw [← he, Equiv.apply_symm_apply]
  let G : ℕ → ℂ := fun k => if hk : k < wordSize dim w then F (fl (e.symm ⟨k, hk⟩)) else 0
  calc ∑ y, F (fl y) = ∑ k : Fin (wordSize dim w), F (fl (e.symm k)) := (Equiv.sum_comp e.symm _).symm
    _ = ∑ k : Fin (wordSize dim w), G k := Finset.sum_congr rfl fun k _ => by simp [G, k.isLt]
    _ = ∑ k ∈ range (wordSize dim w), G k := Fin.sum_univ_eq_sum_range G _
    _ = sumOver dim w fun l => G (wordNum dim w l) := sum_range_wordNum w G
    _ = sumOver dim w F := sumOver_congr dim w fun l hl => by simp [G, wordNum_lt hl, hinv l hl]

/-! ### The matrix forms of the end readings -/

section Entries

variable {ιc : Type} {Hc : ιc → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]
  {A : PieceAlphabet ℂ Hc} (Tt : ∀ π, Matrix (A.PO (A.parent π)) (A.SigCol (A.sig π)) ℂ)

/-- The entry of the end reading of one tree at two mark colours. -/
theorem oneTree_entry {mk : A.Kind} (mt : MTree A mk (some mk)) (g₁ : Matrix Unit mt.Yb ℂ)
    (g₂ : Matrix Unit mt.Ya ℂ) (m m' : A.P mk) :
    (((1 : Matrix (A.P mk) (A.P mk) ℂ) ⊗ₖ g₁) * mt.twoMark Tt * ((1 : Matrix (A.P mk) (A.P mk) ℂ) ⊗ₖ g₂)ᵀ)
        (m, ()) (m', ()) =
      ∑ yb, ∑ ya, g₁ () yb * mt.state Tt m (yb, (m', ya)) * g₂ () ya := by
  have hXT : ∀ a' ya, (((1 : Matrix (A.P mk) (A.P mk) ℂ) ⊗ₖ g₁) * mt.twoMark Tt) (m, ()) (a', ya) =
      ∑ yb, g₁ () yb * mt.state Tt m (yb, (a', ya)) := by
    intro a' ya
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single m]
    · refine Finset.sum_congr rfl fun yb _ => ?_
      simp [Matrix.kroneckerMap_apply, MTree.twoMark]
    · intro a ha
      refine Finset.sum_eq_zero fun yb _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm ha]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single m']
  · simp only [hXT, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
      Finset.sum_mul]
    exact Finset.sum_comm
  · intro a ha
    refine Finset.sum_eq_zero fun ya _ => ?_
    simp [Matrix.transpose_apply, Matrix.kroneckerMap_apply, Ne.symm ha]

/-- The entry of the end reading of two trees at two mark colours. -/
theorem twoTrees_entry {mk : A.Kind} (t₁ t₂ : PieceTree A (some mk)) (g : Matrix t₁.Y t₂.Y ℂ) (m m' : A.P mk) :
    ((t₁.state Tt : Matrix (A.P mk) t₁.Y ℂ) * g * (t₂.state Tt : Matrix (A.P mk) t₂.Y ℂ)ᵀ) m m' =
      ∑ y₁, ∑ y₂, t₁.state Tt m y₁ * g y₁ y₂ * t₂.state Tt m' y₂ := by
  show ∑ y₂, (∑ y₁, t₁.state Tt m y₁ * g y₁ y₂) * t₂.state Tt m' y₂ = _
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

end Entries

/-! ### Costates of generated states -/

section Costates

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {h : EvenFlat M.r M.R M.D} {R : Cert.EvenRoles}
  {ow : Letter → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)}
  (ht : Cert.TrivFlat M.r)

variable (M Dt) in
/-- **The readings of generated states on a word of letters**, each letter `a` read as the general word `ow a`: the
readings of a generated map from the unit at the row-major numbers of the assignments. -/
def LGenState (dim : ℕ → ℕ) (ow : Letter → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)) (w : Word)
    (t : List ℕ → ℂ) : Prop :=
  ∃ g : Spaces.Words.real (Spaces.Words.gl M.R M.D) .empty ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w),
    Spaces.Words.Generated M.d Dt.G g ∧ ∀ l, Valid dim w l → t l = M.r.read g (wordNum dim w l) 0

/-- A generated state on a word of single letters reads on the general word of its letters. -/
theorem GenState.lgen {ℓ : Letter → (evenAug s lay).Sym ⊕ (evenAug s lay).Rem} {dim : ℕ → ℕ} {w : Word}
    {t : List ℕ → ℂ} (hg : GenState M.R M.D M.r ℓ dim Dt.G w t) :
    LGenState M Dt dim (fun a => .letter (ℓ a)) w t := by
  obtain ⟨g, hg, hv⟩ := hg
  obtain ⟨g', hg', hr⟩ := bc_gen_cast_tgt (M := M) (Dt := Dt) (lword_letter ℓ w).symm g hg
  exact ⟨g', hg', fun l hl => (hv l hl).trans (congrFun (congrFun hr _) _).symm⟩

/-- A state read on the general word of single letters is a generated state on the word of letters. -/
theorem LGenState.gen_state {ℓ : Letter → (evenAug s lay).Sym ⊕ (evenAug s lay).Rem} {dim : ℕ → ℕ} {w : Word}
    {t : List ℕ → ℂ} (hg : LGenState M Dt dim (fun a => .letter (ℓ a)) w t) :
    GenState M.R M.D M.r ℓ dim Dt.G w t := by
  obtain ⟨g, hg, hv⟩ := hg
  obtain ⟨g', hg', hr⟩ := bc_gen_cast_tgt (M := M) (Dt := Dt) (lword_letter ℓ w) g hg
  exact ⟨g', hg', fun l hl => (hv l hl).trans (congrFun (congrFun hr _) _).symm⟩

include ht in
/-- **The adjoint of a generated state is a generated map to the unit reading the conjugate state**, on any word
joined to the word of the state by a generated map read as the identity. -/
theorem exists_costate {W : Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)} {w : Word}
    {g : List ℕ → ℂ} (hg : LGenState M Dt R.dim ow w g)
    (ι : Spaces.Words.real (Spaces.Words.gl M.R M.D) W ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w))
    (hι : Spaces.Words.Generated M.d Dt.G ι)
    (hιr : M.r.read ι = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W)))
    (hs : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w)) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W)) :
    ∃ g' : Spaces.Words.real (Spaces.Words.gl M.R M.D) W ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) .empty,
      Spaces.Words.Generated M.d Dt.G g' ∧
      ∀ (k : Fin (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W))) (l : List ℕ), Valid R.dim w l →
        (k : ℕ) = wordNum R.dim w l → singleForm M.r h g' () k = star (g l) := by
  obtain ⟨s₀, hs₀, hv₀⟩ := hg
  refine ⟨ι ≫ M.d.adjoint s₀, Spaces.Words.Generated.comp hι (Spaces.Words.Generated.adjoint hs₀),
    fun k l hl hk => ?_⟩
  have h0 : 0 < M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) .empty) :=
    lt_of_lt_of_eq Nat.zero_lt_one (Cert.osz_unit' ht).symm
  have hk' : (k : ℕ) < M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w)) :=
    lt_of_lt_of_eq k.isLt hs.symm
  show M.r.read (ι ≫ M.d.adjoint s₀) 0 k = _
  rw [Cert.read_comp_fid_right ht ι (M.d.adjoint s₀) hιr hs, read_adjoint_apply s₀ h0 hk', hv₀ l hl]
  show _ = star (M.r.read s₀ (wordNum R.dim w l) 0)
  rw [← hk]

include ht in
/-- **The adjoint of a generated state on a concatenation is a generated map from two intervals to the unit**, reading
the conjugate state at the concatenated assignments. -/
theorem exists_pairCostate {W₁ W₂ : Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)} {w₁ w₂ : Word}
    {g : List ℕ → ℂ} (hg : LGenState M Dt R.dim ow (w₁ ++ w₂) g)
    (ι₁ : Spaces.Words.real (Spaces.Words.gl M.R M.D) W₁ ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₁))
    (hι₁ : Spaces.Words.Generated M.d Dt.G ι₁)
    (hιr₁ : M.r.read ι₁ = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₁)))
    (hs₁ : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₁)) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₁))
    (hz₂ : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₂) = wordSize R.dim w₂)
    (ι₂ : Spaces.Words.real (Spaces.Words.gl M.R M.D) W₂ ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₂))
    (hι₂ : Spaces.Words.Generated M.d Dt.G ι₂)
    (hιr₂ : M.r.read ι₂ = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₂)))
    (hs₂ : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow w₂)) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₂)) :
    ∃ g' : Spaces.Words.real (Spaces.Words.gl M.R M.D) (.tensor W₁ W₂) ⟶
        Spaces.Words.real (Spaces.Words.gl M.R M.D) .empty,
      Spaces.Words.Generated M.d Dt.G g' ∧
      ∀ (k₁ : Fin (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₁)))
        (k₂ : Fin (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₂))) (l₁ l₂ : List ℕ),
        Valid R.dim w₁ l₁ → Valid R.dim w₂ l₂ → (k₁ : ℕ) = wordNum R.dim w₁ l₁ → (k₂ : ℕ) = wordNum R.dim w₂ l₂ →
        pairForm M.r h g' k₁ k₂ = star (g (l₁ ++ l₂)) := by
  obtain ⟨ιj, hιj, hιjr⟩ := exists_joinIso ht ι₁ hι₁ hιr₁ hs₁ ι₂ hι₂ hιr₂ hs₂
  have hsj : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (w₁ ++ w₂))) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (.tensor W₁ W₂)) := by
    rw [osz_lword_append ht, Spaces.Words.real_tensor, Cert.osz_tensor' ht, hs₁, hs₂]
  obtain ⟨g', hg', hv⟩ := exists_costate ht hg ιj hιj hιjr hsj
  refine ⟨g', hg', fun k₁ k₂ l₁ l₂ hl₁ hl₂ hk₁ hk₂ => ?_⟩
  refine hv _ (l₁ ++ l₂) (List.rel_append hl₁ hl₂) ?_
  have e : M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₂) * (k₁ : ℕ) =
      wordNum R.dim w₁ l₁ * wordSize R.dim w₂ := by
    rw [hz₂, hk₁, mul_comm]
  rw [Fin.val_cast, finProdFinEquiv_apply_val, wordNum_append hl₁, ← hk₂]
  show (k₂ : ℕ) + M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) W₂) * (k₁ : ℕ) = _
  rw [e]
  ring

end Costates

/-! ### The end terms -/

section Ends

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {h : EvenFlat M.r M.R M.D} {hP : Dt.P.Unitary M.d} {hE : Dt.E.Isometric M.d}
  {R : Cert.EvenRoles} {hok : Cert.LayOK s lay}
  (ht : Cert.TrivFlat M.r) (hB : Cert.BlocksGenerated Dt) {Q : Cert.PRoles} (hpc : Cert.PcLaws s lay R Q A)
  {M' : Type} [Fintype M'] [DecidableEq M']
  (σ : M' ≃ (Cert.alphaOf M Dt h hP hE lay).P (Cert.mkOf M Dt h hP hE hok))

include ht hB hpc in
/-- **The zero table is an end term**: two copies of one tree of pieces joined by the zero map. -/
theorem isEndTerm_zero :
    IsEndTerm h Dt.P Dt.E hP hE Dt.G (Cert.tensorOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) σ 0 := by
  have := isEmpty_sym (lay := lay) hok.nsym
  obtain ⟨tg, htQ, ht1, ht2⟩ := hpc.coverCopy false 1 (by simp)
  obtain ⟨π, hπ⟩ := exists_piece hpc htQ
  have h1 : (Q.tag π.val).1 = 1 := by rw [hπ]; exact ht1
  obtain ⟨hpar, hsig⟩ := copy0_shape M Dt h hP hE hok hpc false π h1 (by rw [hπ]; exact ht2)
  obtain ⟨pt, -⟩ := exists_node M Dt h hP hE π hsig hpar PieceFill.nil
  refine .inr ⟨pt, pt, pt.bw (wordRem s lay), pt.bw (wordRem s lay),
    pt.benc h (wordRem s lay) (fun _ => Equiv.refl _), pt.benc h (wordRem s lay) (fun _ => Equiv.refl _), 0, 0,
    treeColumns_of_blocks M Dt h hP hE lay ht hB pt, treeColumns_of_blocks M Dt h hP hE lay ht hB pt,
    Spaces.Words.Generated.zero, fun y₁ y₂ => ?_, .inl ?_⟩
  · show (0 : ℂ) = matOf M.r 0 _ _
    rw [matOf_zero]
    rfl
  · ext x y
    show (0 : ℂ) = ((pt.state (Cert.tensorOf M Dt h hP hE lay) :
        Matrix ((Cert.alphaOf M Dt h hP hE lay).P (Cert.mkOf M Dt h hP hE hok)) pt.Y ℂ) *
          (0 : Matrix pt.Y pt.Y ℂ) *
      (pt.state (Cert.tensorOf M Dt h hP hE lay) :
        Matrix ((Cert.alphaOf M Dt h hP hE lay).P (Cert.mkOf M Dt h hP hE hok)) pt.Y ℂ)ᵀ) (σ x) (σ y)
    rw [twoTrees_entry]
    simp

include ht hB hpc in
/-- **Every end term of the strand `A_L`, conjugated and read on the replica colours of the marks, is an end term of
the joint frame** (for Theorem 42.1), at a certificate whose region maps are readings of generated states. -/
theorem isEndTerm_of_endTerm {ow : Letter → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)}
    (hrem : ∀ a : Letter, a.1 < R.letters.length → ∀ o : (evenAug s lay).Rem, o.val = Q.rem a →
      ow a = wordRem s lay o)
    (hRok : ∀ D ∈ R.decoders, ∀ a ∈ D.2.2.1, a.1 < R.letters.length) {S : PlaneMaps (kitL s lay A R).dim ℂ}
    (hS : ∀ w g, S.mem w g → LGenState M Dt R.dim ow w g)
    (term : EndTerm (kitL s lay A R) S) :
    IsEndTerm h Dt.P Dt.E hP hE Dt.G (Cert.tensorOf M Dt h hP hE lay) (Cert.mkOf M Dt h hP hE hok) σ
      (Matrix.of fun x y => star (term.value (kitL s lay A R)
        (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x))
        (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)))) := by
  have := isEmpty_sym (lay := lay) hok.nsym
  have hdim : ∀ x, ¬ x < R.letters.length → (kitL s lay A R).dim x = 0 := fun x hx => roleDim_off hx
  have hdec : ∀ d, d ∉ decsOf R false → ∀ p u, (kitL s lay A R).decEntry d p u = 0 :=
    fun d hd p u => congrFun (congrFun (decEntry_of_not_mem hd) p) u
  have hstrip := stripLaw_of_pcLaws hpc false
  have hdecL := decLaw_of_pcLaws hpc false
  cases term with
  | oneTree t b a hm hb ha =>
    by_cases hg : t.Good R false
    · obtain ⟨mt, hmt⟩ := exists_mtreeReads ht hpc hrem hstrip hdecL hRok t hg hm
      obtain ⟨flb, fla, hvb, hva, hst, heB, heA, hsB, hsB', hsA, hsA', ⟨ιB, hιB, hιBr⟩, ιA, hιA, hιAr⟩ := hmt
      have hwB : t.wordB (viewKit (kitL s lay A R)) = t.wordB (kitL s lay A R) := view_word_b _ t
      have hwA : t.wordA (viewKit (kitL s lay A R)) = t.wordA (kitL s lay A R) := view_word_a _ t
      have hb' : LGenState M Dt R.dim ow (t.wordB (viewKit (kitL s lay A R))) b := by
        rw [hwB]; exact hS _ _ hb
      have ha' : LGenState M Dt R.dim ow (t.wordA (viewKit (kitL s lay A R))) a := by
        rw [hwA]; exact hS _ _ ha
      obtain ⟨g₁', hg₁', hg₁v⟩ := exists_costate ht hb' ιB hιB hιBr (hsB'.trans hsB.symm)
      obtain ⟨g₂', hg₂', hg₂v⟩ := exists_costate ht ha' ιA hιA hιAr (hsA'.trans hsA.symm)
      refine .inl ⟨mt, mt.bwB (wordRem s lay), mt.bwA (wordRem s lay),
        mt.encB h (wordRem s lay) (fun _ => Equiv.refl _), mt.encA h (wordRem s lay) (fun _ => Equiv.refl _),
        Matrix.of fun _ yb => singleForm M.r h g₁' () (mt.encB h (wordRem s lay) (fun _ => Equiv.refl _) yb),
        Matrix.of fun _ ya => singleForm M.r h g₂' () (mt.encA h (wordRem s lay) (fun _ => Equiv.refl _) ya),
        g₁', g₂', markedColumnsB_of_blocks M Dt h hP hE lay ht hB mt,
        markedColumnsA_of_blocks M Dt h hP hE lay ht hB mt, hg₁', hg₂', fun _ => rfl, fun _ => rfl, ?_⟩
      ext x y
      rw [Matrix.of_apply, viewEnd_oneTree, Matrix.submatrix_apply, Matrix.of_apply, oneTree_entry]
      symm
      calc _ = ∑ yb, ∑ ya, star (b (flb yb)) *
            t.val (viewKit (kitL s lay A R))
              (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x))
              (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) (flb yb ++ fla ya) *
              star (a (fla ya)) := by
            refine Finset.sum_congr rfl fun yb _ => Finset.sum_congr rfl fun ya _ => ?_
            rw [Matrix.of_apply, Matrix.of_apply, hst (σ x) yb (σ y) ya, hg₁v _ (flb yb) (hvb yb) (heB yb),
              hg₂v _ (fla ya) (hva ya) (heA ya)]
            rfl
        _ = ∑ yb, sumOver R.dim (t.wordA (viewKit (kitL s lay A R))) fun za => star (b (flb yb)) *
            t.val (viewKit (kitL s lay A R))
              (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x))
              (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) (flb yb ++ za) *
              star (a za) :=
            Finset.sum_congr rfl fun yb _ => sum_eq_sumOver fla _ hsA hva heA fun za => star (b (flb yb)) *
              t.val (viewKit (kitL s lay A R))
                (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x))
                (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) (flb yb ++ za) *
                star (a za)
        _ = sumOver R.dim (t.wordB (viewKit (kitL s lay A R))) fun yb =>
            sumOver R.dim (t.wordA (viewKit (kitL s lay A R))) fun za => star (b yb) *
              t.val (viewKit (kitL s lay A R))
                (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x))
                (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) (yb ++ za) *
                star (a za) :=
            sum_eq_sumOver flb _ hsB hvb heB fun yb =>
              sumOver R.dim (t.wordA (viewKit (kitL s lay A R))) fun za => star (b yb) *
                t.val (viewKit (kitL s lay A R))
                  (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x))
                  (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) (yb ++ za) *
                  star (a za)
        _ = _ := by rw [hwB, hwA]; rfl
    · have hz : (Matrix.of fun x y => star ((EndTerm.oneTree t b a hm hb ha : EndTerm (kitL s lay A R) S).value
          (kitL s lay A R)
            (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x))
            (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)))) = 0 := by
        ext x y
        rw [Matrix.of_apply, value_oneTree_eq_zero (kitL s lay A R) R hdim hdec t b a hm hb ha hg, star_zero]
        rfl
      rw [hz]
      exact isEndTerm_zero ht hB hpc σ
  | twoTrees t u g swap h₁ h₂ hg =>
    by_cases hgood : t.Good R false ∧ u.Good R false
    · obtain ⟨pt₁, hpt₁⟩ := exists_treeReads ht hpc hrem hstrip hdecL hRok t hgood.1 h₁
      obtain ⟨pt₂, hpt₂⟩ := exists_treeReads ht hpc hrem hstrip hdecL hRok u hgood.2 h₂
      obtain ⟨fl₁, hv₁, hm₁, hb₁, hs₁, hs₁', ι₁, hι₁, hι₁r⟩ := hpt₁
      obtain ⟨fl₂, hv₂, hm₂, hb₂, hs₂, hs₂', ι₂, hι₂, hι₂r⟩ := hpt₂
      have hw₁ : t.word (viewKit (kitL s lay A R)) = t.word (kitL s lay A R) := view_word _ t
      have hw₂ : u.word (viewKit (kitL s lay A R)) = u.word (kitL s lay A R) := view_word _ u
      cases swap
      · simp only [Bool.false_eq_true, ↓reduceIte] at hg
        have hg' : LGenState M Dt R.dim ow
            (t.word (viewKit (kitL s lay A R)) ++ u.word (viewKit (kitL s lay A R))) g := by
          rw [hw₁, hw₂]; exact hS _ _ hg
        obtain ⟨g', hg'g, hg'v⟩ := exists_pairCostate ht hg' ι₁ hι₁ hι₁r (hs₁'.trans hs₁.symm) hs₂ ι₂ hι₂ hι₂r
          (hs₂'.trans hs₂.symm)
        refine .inr ⟨pt₁, pt₂, pt₁.bw (wordRem s lay), pt₂.bw (wordRem s lay),
          pt₁.benc h (wordRem s lay) (fun _ => Equiv.refl _), pt₂.benc h (wordRem s lay) (fun _ => Equiv.refl _),
          Matrix.of fun y₁ y₂ => pairForm M.r h g' (pt₁.benc h (wordRem s lay) (fun _ => Equiv.refl _) y₁)
            (pt₂.benc h (wordRem s lay) (fun _ => Equiv.refl _) y₂), g',
          treeColumns_of_blocks M Dt h hP hE lay ht hB pt₁, treeColumns_of_blocks M Dt h hP hE lay ht hB pt₂,
          hg'g, fun _ _ => rfl, .inl ?_⟩
        ext x y
        rw [Matrix.of_apply, viewEnd_twoTrees]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Eq.trans ?_ (twoTrees_entry (Cert.tensorOf M Dt h hP hE lay) pt₁ pt₂ _ (σ x) (σ y)).symm
        symm
        calc _ = ∑ y₁, ∑ y₂, t.val (viewKit (kitL s lay A R))
                (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x)) 0 (fl₁ y₁) *
              star (g (fl₁ y₁ ++ fl₂ y₂)) * u.val (viewKit (kitL s lay A R))
                (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) 0 (fl₂ y₂) := by
              refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
              rw [Matrix.of_apply, hm₁ (σ x) y₁, hm₂ (σ y) y₂,
                hg'v _ _ (fl₁ y₁) (fl₂ y₂) (hv₁ y₁) (hv₂ y₂) (hb₁ y₁) (hb₂ y₂)]
              rfl
          _ = ∑ y₁, sumOver R.dim (u.word (viewKit (kitL s lay A R))) fun z =>
              t.val (viewKit (kitL s lay A R))
                (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x)) 0 (fl₁ y₁) *
                star (g (fl₁ y₁ ++ z)) *
                u.val (viewKit (kitL s lay A R))
                  (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) 0 z :=
              Finset.sum_congr rfl fun y₁ _ => sum_eq_sumOver fl₂ _ hs₂ hv₂ hb₂ fun z =>
                t.val (viewKit (kitL s lay A R))
                  (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x)) 0 (fl₁ y₁) *
                  star (g (fl₁ y₁ ++ z)) *
                  u.val (viewKit (kitL s lay A R))
                    (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) 0 z
          _ = sumOver R.dim (t.word (viewKit (kitL s lay A R))) fun y' =>
              sumOver R.dim (u.word (viewKit (kitL s lay A R))) fun z =>
                t.val (viewKit (kitL s lay A R))
                  (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x)) 0 y' *
                  star (g (y' ++ z)) *
                  u.val (viewKit (kitL s lay A R))
                    (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) 0 z :=
              sum_eq_sumOver fl₁ _ hs₁ hv₁ hb₁ fun y' =>
                sumOver R.dim (u.word (viewKit (kitL s lay A R))) fun z =>
                  t.val (viewKit (kitL s lay A R))
                    (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x)) 0 y' *
                    star (g (y' ++ z)) *
                    u.val (viewKit (kitL s lay A R))
                      (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) 0 z
          _ = _ := by rw [hw₁, hw₂]; rfl
      · simp only [↓reduceIte] at hg
        have hg' : LGenState M Dt R.dim ow
            (u.word (viewKit (kitL s lay A R)) ++ t.word (viewKit (kitL s lay A R))) g := by
          rw [hw₁, hw₂]; exact hS _ _ hg
        obtain ⟨g', hg'g, hg'v⟩ := exists_pairCostate ht hg' ι₂ hι₂ hι₂r (hs₂'.trans hs₂.symm) hs₁ ι₁ hι₁ hι₁r
          (hs₁'.trans hs₁.symm)
        refine .inr ⟨pt₂, pt₁, pt₂.bw (wordRem s lay), pt₁.bw (wordRem s lay),
          pt₂.benc h (wordRem s lay) (fun _ => Equiv.refl _), pt₁.benc h (wordRem s lay) (fun _ => Equiv.refl _),
          Matrix.of fun y₂ y₁ => pairForm M.r h g' (pt₂.benc h (wordRem s lay) (fun _ => Equiv.refl _) y₂)
            (pt₁.benc h (wordRem s lay) (fun _ => Equiv.refl _) y₁), g',
          treeColumns_of_blocks M Dt h hP hE lay ht hB pt₂, treeColumns_of_blocks M Dt h hP hE lay ht hB pt₁,
          hg'g, fun _ _ => rfl, .inr ?_⟩
        ext x y
        rw [Matrix.of_apply, viewEnd_twoTrees]
        simp only [↓reduceIte]
        refine Eq.trans ?_ (twoTrees_entry (Cert.tensorOf M Dt h hP hE lay) pt₁ pt₂ _ (σ x) (σ y)).symm
        symm
        calc _ = ∑ y₁, ∑ y₂, t.val (viewKit (kitL s lay A R))
                (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x)) 0 (fl₁ y₁) *
              star (g (fl₂ y₂ ++ fl₁ y₁)) * u.val (viewKit (kitL s lay A R))
                (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) 0 (fl₂ y₂) := by
              refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
              rw [Matrix.transpose_apply, Matrix.of_apply, hm₁ (σ x) y₁, hm₂ (σ y) y₂,
                hg'v _ _ (fl₂ y₂) (fl₁ y₁) (hv₂ y₂) (hv₁ y₁) (hb₂ y₂) (hb₁ y₁)]
              rfl
          _ = ∑ y₁, sumOver R.dim (u.word (viewKit (kitL s lay A R))) fun z =>
              t.val (viewKit (kitL s lay A R))
                (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x)) 0 (fl₁ y₁) *
                star (g (z ++ fl₁ y₁)) *
                u.val (viewKit (kitL s lay A R))
                  (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) 0 z :=
              Finset.sum_congr rfl fun y₁ _ => sum_eq_sumOver fl₂ _ hs₂ hv₂ hb₂ fun z =>
                t.val (viewKit (kitL s lay A R))
                  (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x)) 0 (fl₁ y₁) *
                  star (g (z ++ fl₁ y₁)) *
                  u.val (viewKit (kitL s lay A R))
                    (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) 0 z
          _ = sumOver R.dim (t.word (viewKit (kitL s lay A R))) fun y' =>
              sumOver R.dim (u.word (viewKit (kitL s lay A R))) fun z =>
                t.val (viewKit (kitL s lay A R))
                  (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x)) 0 y' *
                  star (g (z ++ y')) *
                  u.val (viewKit (kitL s lay A R))
                    (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) 0 z :=
              sum_eq_sumOver fl₁ _ hs₁ hv₁ hb₁ fun y' =>
                sumOver R.dim (u.word (viewKit (kitL s lay A R))) fun z =>
                  t.val (viewKit (kitL s lay A R))
                    (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x)) 0 y' *
                    star (g (z ++ y')) *
                    u.val (viewKit (kitL s lay A R))
                      (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)) 0 z
          _ = _ := by rw [hw₁, hw₂]; rfl
    · have hz : (Matrix.of fun x y => star ((EndTerm.twoTrees t u g swap h₁ h₂ hg : EndTerm (kitL s lay A R) S).value
          (kitL s lay A R)
            (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ x))
            (((Cert.numOf M Dt h hP hE lay).pn (Cert.mkOf M Dt h hP hE hok)).idx (σ y)))) = 0 := by
        ext x y
        rw [Matrix.of_apply, value_twoTrees_eq_zero (kitL s lay A R) R hdim hdec t u g swap h₁ h₂ hg hgood,
          star_zero]
        rfl
      rw [hz]
      exact isEndTerm_zero ht hB hpc σ

end Ends

end SymPlGH.Decision.Even.Open
