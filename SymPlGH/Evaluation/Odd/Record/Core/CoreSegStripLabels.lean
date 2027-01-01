module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed

/-!
# The labels of the word subdivisions from the identities of their blocks

Lemma 14.36, with Section 12.

When the blocks of the nested fold of a core satisfy their identities with the codes of the directions `coreDCode`, the
label of the fold at the place of the directions of a reached word subdivision is, on the support of its entry, the
label of the direction of the entry read through the injective code `Fin.castLE` (`CoreSegHyps.labS_castLE`): the
entry lies in the direction fibre of its own label (`entryDir_iff`), and the identities of the word subdivision give
the label of the fold on that fibre. These are the premises `hφ` and `hlabS` of `preFacts_coreSeg`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open EvenProg (rootAt)

section Labels

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q r₀ : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop}
  {localL stripL leafL : ℕ → Bool} {nC : ℕ}
  {oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop} {carries : Fin S.coupons → Bool}
  {lab : ℕ → (Fin N → Fin q) → Fin r₀}
  {lSup : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → List (List ℕ)}
  {lDir : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → Fin (coreDirN Ev.P) → List (List ℕ)}
  {lOut : CExpr S → ℕ → ℕ → H → H → Fin M.blocks → Fin nC → List (List ℕ)}
  {idIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ}
  {locSup : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → List (ℕ × Fin (coreDirN Ev.P))}
  {locDir : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → Fin (coreDirN Ev.P) → List (ℕ × Fin (coreDirN Ev.P))}
  {wtIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin nC → ℕ} {repB : Fin nC → Fin M.blocks}
  {sLab : CExpr S → ℕ → H → H → ℕ → Fin M.blocks → ℕ}
  {tensPairs : CExpr S → ℕ → H → H → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P))}
  {tensDir : CExpr S → ℕ → H → H → Fin (coreDirN Ev.P) → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P))}
  {outLeftB : Fin (coreDirN Ev.P) → Fin M.blocks} {repO : Fin nC → Fin M.blocks}
  {Lb : ℕ} {rel : ℕ → (Fin N → Fin q) → Prop} {p₀ : CoreVisit.Of Wk × ℕ × ℕ}

/-- **The label of the fold at the place of the directions of a word subdivision is the coded label of the direction
of its entry** (Lemma 14.36; the premises `hφ`, `hlabS` of `preFacts_coreSeg` at `φ := Fin.castLE hdir`): on the
support of the entry of a reached word subdivision, the entry lies in the direction fibre of its own label, where the
identities of the subdivision give the label of the fold. -/
theorem CoreSegHyps.labS_castLE (hdir : coreDirN Ev.P + 1 ≤ r₀)
    (Hs : CoreSegHyps Wk Ev ok D localL stripL leafL oc carries lab lSup lDir lOut idIdx locSup locDir wtIdx repB sLab
      (coreDCode Wk Ev hdir) tensPairs tensDir outLeftB repO Lb rel p₀) :
    ∀ v t st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (v, t, st) →
      v.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z,
        CoreVisit.entryNZ Wk Ev ok D v col z →
          lab (sLab (.comp f g) v.row.off v.row.ρ v.s (coreArmBlock Wk Ev leafL nC carries st f) col) z =
            Fin.castLE hdir (dirLabel Wk Ev v col z) := by
  intro v t st f g hv hn hk col z hz
  obtain ⟨hok, hD, g', r', he⟩ := hz
  have hdl : dirLabel Wk Ev v col z =
      (coreDirCode Ev.P (r', CoreVisit.topOf Wk v z, v.tw z)).castSucc := by
    unfold dirLabel
    rw [he]
  have hdr : CoreVisit.DrF Wk Ev ok D localL stripL leafL v col (coreDirCode Ev.P (r', CoreVisit.topOf Wk v z, v.tw z))
      z := by
    unfold CoreVisit.DrF
    rw [hn, hk]
    exact (entryDir_iff Wk Ev ok D v col _ z).mpr ⟨⟨hok, hD, g', r', he⟩, hdl⟩
  have h := (((Hs.stripS v t st f g hv hn hk col z).2.1 _).mp hdr).2
  rw [h, hdl]
  rfl

end Labels

end SymPlGH.Evaluation.Odd.Record
