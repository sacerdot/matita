(* Questo documento fa parte della libreria digitale HELM (http://helm.cs.unibo.it)
   ed è distribuito ai sensi della licenza GNU GPL versione 2
*)

include "canale/eminenza/nomi_ap_legati_1.ma".
include "canale/eminenza/sostituzione.ma".
include "canale/eminenza/introduzione.ma".
include "canale/notazione/conversione_alpha.ma".

(* Passo alpha **************************************************************)

inductive astep: relation2 (𝕋) (𝕋) ≝
| astep_i (C) (T:𝕋) (x1) (x2):
  x1 ⧸= x2 → x2 ⧸ϵ ℱT → x2 ⧸ϵ ℬ[x1]T →
  astep (C❬𝛌x1.T❭) (C❬𝛌x2.⦋x2/x1⦌T❭)
.

interpretation
  "passo alpha (termine)"
  'PassoAlpha T1 T2 = (astep T1 T2).

include "canale/eminenza/sostituzione_ap_liberi.ma".
include "canale/eminenza/sostituzione_ap_legati_1.ma".

lemma astep_simmetrica:
      symmetric … astep.
#T1 #T2 * -T1 -T2
#C #T #x1 #x2 #Hnx12 #H1nx2 #H2nx2
>(sost_sost_inversa x1 x2 T) in ⊢ (??%);
[ @astep_i |*: // ]
[ /2 width=1 by/
| /4 width=2 by in_liberi_sost_des_refs_refl/
| /4 width=3 by in_ap_legati_1_des_sost_sestesso, in_ap_legati_1_des_liberi/
]
qed-.
