module

public import SymPlGH.Decision.Even.Open.FoldedEmission
public import SymPlGH.Decision.Even.Open.KitCert
public import SymPlGH.Decision.Even.Open.OldCert
public import SymPlGH.Even.Direct.CompressedNaturality

/-!
# The diagonal reader test in the kit of a certificate

Section 42, the diagonal reader test, and Lemma 14.11 (the unshaded leaf with repeated host: the diagonal
reader test emits the genuine cup with one leg entering `L` and the other feeding the tested decoder
at the hub). At a passing
certificate every current `M` of the bank of a shore has a decoder of that shore on the dual letter of `M`, and at
every colour `x` the diagonal block of the passage of the shore on `M` applied to the vacuum of `M` is the reader
constant of the shore times the column of that decoder at `x` (`diagReader_cert`); the reader constant is invertible
(`readerConst_ne_zero`). In the kit of the certificate this is the folded emission of the white leaf
(`foldedEmission_cert`): the diagonal block of the passage on a current, applied to its vacuum, is an invertible
constant times the column of a listed decoder on the dual letter. It holds at every passing certificate, with or
without remainders.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

variable {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}

/-- **The reader constant of a shore is invertible** at a passing certificate. -/
theorem readerConst_ne_zero (hv : Cert.evenValid Cert.moreQ c cc s = true)
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A) (sh : Bool) :
    (evenAug s (Cert.layOf s)).mat A ((Cert.bankRolesOf s).cslot sh) 0 0 ≠ 0 := by
  have hvT := Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV (Cert.evenValid_moreV_of_moreP
    (Cert.evenValid_moreP_of_moreG (Cert.evenValid_moreG_of_moreQ hv))))
  intro h
  have := (Cert.bankLaws_of_moreT hvT hlits hex).1.constInv sh
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- **The diagonal reader test** at a passing certificate (Theorem 42.1, test 4): every current `M` of the bank of the
shore `sh` has a decoder `d` of that shore on the dual letter of `M`, and at every colour `x` the diagonal block
`h^M_{xx}` of the passage of the shore applied to the vacuum `ω_M` is the reader constant of the shore times the
column of `d` at `x`. -/
theorem diagReader_cert (hv : Cert.evenValid Cert.moreQ c cc s = true)
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A) {sh : Bool}
    {M : Letter} (hM : certBank (Cert.bankRolesOf s) sh M) :
    ∃ d ∈ decsOf (Cert.rolesOf s) sh,
      (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).decWord sh d = [(M.1, !M.2)] ∧
      ∀ x < (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).q, ∀ a < (Cert.rolesOf s).dim M.1,
        ∑ b ∈ Finset.range ((Cert.rolesOf s).dim M.1),
          wordBlock (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).q
              ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).pass sh) [M] x x [a] [b] *
            certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A) M b =
          (evenAug s (Cert.layOf s)).mat A ((Cert.bankRolesOf s).cslot sh) 0 0 *
            (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).decEntry sh d x [a] := by
  have hvT := Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV (Cert.evenValid_moreV_of_moreP
    (Cert.evenValid_moreP_of_moreG (Cert.evenValid_moreG_of_moreQ hv))))
  have hBk := (Cert.bankLaws_of_moreT hvT hlits hex).1
  have hbok := bankOK_of_moreT hvT hex
  have hnd := (Cert.complLaws_of_moreQ hv hlits hex).curLetters
  obtain ⟨m, hm, rfl, rfl⟩ := hM
  obtain ⟨i, hi, hmi⟩ := List.getElem_of_mem hm
  have hcur : (Cert.bankRolesOf s).cur i = m := by
    rw [← hmi]
    exact List.getD_eq_getElem _ _ hi
  obtain ⟨r, hr, hri⟩ := hBk.readerCover i hi
  have hrd : r.2 < (Cert.rolesOf s).decoders.length := by
    rw [Cert.bankOK] at hbok
    simp only [Bool.and_eq_true] at hbok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hG⟩, -⟩, -⟩ := hbok
    have := List.all_eq_true.1 hG r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.2
  obtain ⟨hw, hsh, hsum⟩ := hBk.reader r hr
  rw [hri, hcur] at hw hsh
  have hmem : r.2 ∈ decsOf (Cert.rolesOf s) m.1 := by
    simp only [decsOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hrd, hsh⟩
  refine ⟨r.2, hmem, hw, fun x hx a ha => ?_⟩
  have h1 := hsum x hx a (by rw [hri, hcur]; exact ha)
  rw [hri, hcur] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [certVac_of_mem hnd _ hm b]
    rfl
  · rw [decEntry_of_mem hmem]
    congr 1
    show _ = (evenAug s (Cert.layOf s)).mat A ((Cert.rolesOf s).decoders.getD r.2 default).2.2.2 x
      (Cert.flatOf (Cert.dimsOf (Cert.rolesOf s).dim ((Cert.rolesOf s).decoders.getD r.2 default).2.2.1) [a])
    rw [hw]
    exact congrArg (fun z => (evenAug s (Cert.layOf s)).mat A ((Cert.rolesOf s).decoders.getD r.2 default).2.2.2 x z)
      (flatOf_single _ _ a).symm

/-- **The folded emission holds at every passing certificate** (Theorem 42.1, test 4, the diagonal reader test), with
the reader constant of the shore as the constant. -/
theorem foldedEmission_cert (hv : Cert.evenValid Cert.moreQ c cc s = true)
    (hlits : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A) :
    FoldedEmission (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (certBank (Cert.bankRolesOf s))
      (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A)) (decsOf (Cert.rolesOf s)) := by
  intro sh N hN
  obtain ⟨d, hd, hw, hsum⟩ := diagReader_cert hv hlits hex hN
  refine ⟨d, hd, hw, _, readerConst_ne_zero hv hlits hex sh, fun x hx a ha => ?_⟩
  rw [← hsum x hx a ha, Fin.sum_univ_eq_sum_range
    (fun b => (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).pass sh N x x a b *
      certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A) N b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wordBlock_single]
  simp only [hx, ↓reduceIte]

end SymPlGH.Decision.Even.Open
