module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafInputs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtSegment

/-!
# The word tables of a core from the segment of the word tables

Lemma 14.36 (the word table of a word subdivision at a column and a class is
read on the diagonal of the tuples, the readings of the far and the dual letter of every letter
agreeing), Lemmas 14.36 and 14.37, with the quotient lemma of Lemma 12.4.

At a word subdivision visited at the right lift `ρ` and placed at the key `keyOf` of the segment of the word tables
(`coreWtDefs`), the word table at a column and a class is the definition of the segment at the key and the table of
the column and the class (`coreWtIdx`). Where at every reached word subdivision the fibres of the readings of its
letters are those of two labels, the diagonal `dg` is the agreement of the labels on the domain, and the table at
a column and a class holds on the domain exactly at the reached columns where the image of the column lies in the class
(`CoreWtKeyFacts`), the word tables of the core are those of the segment (`coreSegWordTables_of_segment`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

section Segment

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {T : LiftedLetters R n H} (VC : WordClasses T M) (Wk : CoreWalk R S H d mv (Fin N → Fin q))
  (Ev : CoreEval Wk M hsize Λ val) (ok : H → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop)
  (localL stripL leafL : ℕ → Bool) (carries : Fin S.coupons → Bool) {r : ℕ}
  (lab : ℕ → (Fin N → Fin q) → Fin r) (pre : FoldDefs r)

/-- **The index of the word table of a word subdivision in the segment**: the start of its key and the table of the
column and the class after the agreements and the diagonal. -/
def coreWtIdx (b mW nt : ℕ) (keyOf : CExpr S → ℕ → H → ℕ) (tOf : Fin M.blocks → Fin VC.classes → ℕ) :
    CExpr S → ℕ → H → H → Fin M.blocks → Fin VC.classes → ℕ :=
  fun c off ρ _ col K => b + keyOf c off ρ * coreWtWidth mW nt + (mW + 1 + tOf col K)

variable {κ : Type} (mW cnt nt : ℕ) (mOf : κ → ℕ) (bF bG : κ → ℕ → ℕ) (tab : κ → ℕ → ℕ) (keys : List κ) (b : ℕ)
  (tOf : Fin M.blocks → Fin VC.classes → ℕ)
  (colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks))
  (dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop)

/-- **The facts of the segment at the key of a word subdivision** `w` at the composite `f ; g`: the key has at most
`mW` letters and its fibres and tables lie before the segment; at every letter the fibres of the far and of the dual
reading are those of the labels `F`, `G` at the values `v`, the far label taking one of them on the domain; the
diagonal is the agreement of the labels on the domain; and the table at a column and a class holds on the domain
exactly at the reached columns where the image of the column lies in the class at the lift of the child. -/
structure CoreWtKeyFacts (w : CoreVisit.Of Wk) (f g : CExpr S) (i : ℕ) (hi : i < keys.length)
    (F G : ℕ → (Fin N → Fin q) → Fin r) (v : ℕ → Fin r) : Prop where
  hm : mOf keys[i] ≤ mW
  htab : ∀ t < nt, tab keys[i] t < b
  hb : ∀ k < mOf keys[i], ∀ j < cnt, bF keys[i] k + j < b ∧ bG keys[i] k + j < b
  hF : ∀ k < mOf keys[i], ∀ j < cnt, ∀ z,
    FoldRel D (fun _ _ => False) lab pre (bF keys[i] k + j) z ↔ D z ∧ F k z = v j
  hG : ∀ k < mOf keys[i], ∀ j < cnt, ∀ z,
    FoldRel D (fun _ _ => False) lab pre (bG keys[i] k + j) z ↔ D z ∧ G k z = v j
  hv : ∀ k < mOf keys[i], ∀ z, D z → ∃ j < cnt, F k z = v j
  hdg : ∀ z, D z → (dg w z ↔ ∀ k < mOf keys[i], F k z = G k z)
  hrel : ∀ col K z, FoldRel D (fun _ _ => False) lab pre (tab keys[i] (tOf col K)) z ↔
    ok w.row.ρ col ∧ D z ∧
      (colMap w z col).bind (VC.classOf (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ) = some K

/-- **The word tables of a core from the segment of the word tables** (Section 12): with the outer
identities at `idIdx`, the word tables at `coreWtIdx`, the classes of a family of word classes and the facts of the
segment at the keys of the reached word subdivisions. -/
theorem coreSegWordTables_of_segment
    (oc : CoreVisit.Of Wk → Fin M.blocks → Fin VC.classes → (Fin N → Fin q) → Prop) (Lb : ℕ)
    (idIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin VC.classes → ℕ) (p₀ : CoreVisit.Of Wk × ℕ × ℕ)
    (identLt : ∀ c off ρ s col K, coreKind localL stripL leafL c = .ident → idIdx c off ρ s col K < Lb)
    (identO : ∀ w tv st, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .ident → ∀ col K z,
        oc w col K z ↔ D z ∧ FoldRel D (fun _ _ => False) lab pre (idIdx w.row.node w.row.off w.row.ρ w.s col K) z)
    (hpre : CoreWtPlaced pre mW cnt nt mOf bF bG tab keys b) (keyOf : CExpr S → ℕ → H → ℕ)
    (htOf : ∀ col K, tOf col K < nt)
    (hkey : ∀ c off ρ, coreKind localL stripL leafL c = .strip → keyOf c off ρ < keys.length)
    (hLb : b + keys.length * coreWtWidth mW nt ≤ Lb)
    (F G : CoreVisit.Of Wk → ℕ → (Fin N → Fin q) → Fin r) (v : ℕ → Fin r)
    (hfacts : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) → w.row.node = .comp f g →
      ∀ hk : coreKind localL stripL leafL (.comp f g) = .strip,
        CoreWtKeyFacts VC Wk ok D lab pre mW cnt nt mOf bF bG tab keys b tOf colMap dg w f g
          (keyOf (.comp f g) w.row.off w.row.ρ) (hkey _ _ _ hk) (F w) (G w) v)
    (hcov : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z b', D z → ok w.row.ρ col →
        colMap w z col = some b' →
          (VC.classOf (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ b').isSome) :
    CoreSegWordTables Wk Ev ok D localL stripL leafL VC.classes carries oc (FoldRel D (fun _ _ => False) lab pre) Lb
      idIdx (coreWtIdx VC b mW nt keyOf tOf) (fun K => (VC.rep K).2) VC.classOf colMap dg p₀ := by
  have hrelT : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip → ∀ col K z,
        FoldRel D (fun _ _ => False) lab pre
            (coreWtIdx VC b mW nt keyOf tOf (.comp f g) w.row.off w.row.ρ w.s col K) z ↔
          ok w.row.ρ col ∧ D z ∧ dg w z ∧
            (colMap w z col).bind (VC.classOf (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ) =
              some K := by
    intro w tv st f g hw hc hk col K z
    have Hf := hfacts w tv st f g hw hc hk
    have hi := hkey _ w.row.off w.row.ρ hk
    unfold coreWtIdx
    rw [foldRel_coreWtTab D lab hpre hi (htOf col K) (Hf.htab _ (htOf col K)), Hf.hrel,
      foldRel_coreWtDiag D lab hpre hi Hf.hm]
    have heq : ∀ k (hk' : k < mOf keys[keyOf (.comp f g) w.row.off w.row.ρ]),
        (FoldRel D (fun _ _ => False) lab pre (b + keyOf (.comp f g) w.row.off w.row.ρ * coreWtWidth mW nt + k) z ↔
          D z ∧ F w k z = G w k z) := fun k hk' =>
      foldRel_coreWtEq_labels D lab hpre hi hk' Hf.hm (Hf.hb k hk') (F w k) (G w k) v (Hf.hF k hk')
        (Hf.hG k hk') (Hf.hv k hk') z
    constructor
    · rintro ⟨hd, ⟨hok, -, hcl⟩, -, hK⟩
      refine ⟨hok, hd, (Hf.hdg z hd).mpr fun k hk' => ((heq k hk').mp (hK k hk')).2, hcl⟩
    · rintro ⟨hok, hd, hdg, hcl⟩
      exact ⟨hd, ⟨hok, hd, hcl⟩, hd, fun k hk' => (heq k hk').mpr ⟨hd, (Hf.hdg z hd).mp hdg k hk'⟩⟩
  refine coreSegWordTables_of_classes VC Wk Ev ok D localL stripL leafL carries oc
    (FoldRel D (fun _ _ => False) lab pre) Lb idIdx (coreWtIdx VC b mW nt keyOf tOf) colMap dg p₀ identLt identO
    (fun c off ρ s col K hk => ?_) (fun w tv st f g hw hc hk col K z hok => ?_)
    (fun w tv st f g hw hc hk col K z h => ((hrelT w tv st f g hw hc hk col K z).mp h).1) hcov
  · have hi := hkey c off ρ hk
    have ht := htOf col K
    unfold coreWtIdx
    calc b + keyOf c off ρ * coreWtWidth mW nt + (mW + 1 + tOf col K)
        < b + keyOf c off ρ * coreWtWidth mW nt + coreWtWidth mW nt := by unfold coreWtWidth; omega
      _ = b + (keyOf c off ρ + 1) * coreWtWidth mW nt := by rw [Nat.succ_mul]; omega
      _ ≤ b + keys.length * coreWtWidth mW nt := Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
      _ ≤ Lb := hLb
  · rw [hrelT w tv st f g hw hc hk col K z]
    exact ⟨fun h => h.2, fun h => ⟨hok, h⟩⟩

end Segment

end SymPlGH.Evaluation.Odd.Record
