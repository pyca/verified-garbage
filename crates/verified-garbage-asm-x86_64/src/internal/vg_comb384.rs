//! bench/ only: a prototype of [k]P on P-384 by the slope-plane shared comb, unverified.
#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_comb384() {
    core::arch::naked_asm!(
        r#"movabs rax, 0
mov QWORD PTR [rdi+78848], rax
movabs rax, 1125917086711804
mov QWORD PTR [rdi+78856], rax
movabs rax, 0
mov QWORD PTR [rdi+78864], rax
movabs rax, 0
mov QWORD PTR [rdi+78872], rax
movabs rax, 0
mov QWORD PTR [rdi+78880], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+78888], rax
movabs rax, 0
mov QWORD PTR [rdi+78896], rax
movabs rax, 0
mov QWORD PTR [rdi+78904], rax
movabs rax, 0
mov QWORD PTR [rdi+78912], rax
movabs rax, 1125882726973432
mov QWORD PTR [rdi+78920], rax
movabs rax, 0
mov QWORD PTR [rdi+78928], rax
movabs rax, 0
mov QWORD PTR [rdi+78936], rax
movabs rax, 0
mov QWORD PTR [rdi+78944], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+78952], rax
movabs rax, 0
mov QWORD PTR [rdi+78960], rax
movabs rax, 0
mov QWORD PTR [rdi+78968], rax
movabs rax, 0
mov QWORD PTR [rdi+78976], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+78984], rax
movabs rax, 0
mov QWORD PTR [rdi+78992], rax
movabs rax, 0
mov QWORD PTR [rdi+79000], rax
movabs rax, 0
mov QWORD PTR [rdi+79008], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+79016], rax
movabs rax, 0
mov QWORD PTR [rdi+79024], rax
movabs rax, 0
mov QWORD PTR [rdi+79032], rax
movabs rax, 0
mov QWORD PTR [rdi+79040], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+79048], rax
movabs rax, 0
mov QWORD PTR [rdi+79056], rax
movabs rax, 0
mov QWORD PTR [rdi+79064], rax
movabs rax, 0
mov QWORD PTR [rdi+79072], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+79080], rax
movabs rax, 0
mov QWORD PTR [rdi+79088], rax
movabs rax, 0
mov QWORD PTR [rdi+79096], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+79104], rax
movabs rax, 1125917086711804
mov QWORD PTR [rdi+79112], rax
movabs rax, 0
mov QWORD PTR [rdi+79120], rax
movabs rax, 0
mov QWORD PTR [rdi+79128], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79136], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+79144], rax
movabs rax, 0
mov QWORD PTR [rdi+79152], rax
movabs rax, 0
mov QWORD PTR [rdi+79160], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+79168], rax
movabs rax, 1125882726973432
mov QWORD PTR [rdi+79176], rax
movabs rax, 0
mov QWORD PTR [rdi+79184], rax
movabs rax, 0
mov QWORD PTR [rdi+79192], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79200], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+79208], rax
movabs rax, 0
mov QWORD PTR [rdi+79216], rax
movabs rax, 0
mov QWORD PTR [rdi+79224], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79232], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+79240], rax
movabs rax, 0
mov QWORD PTR [rdi+79248], rax
movabs rax, 0
mov QWORD PTR [rdi+79256], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79264], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+79272], rax
movabs rax, 0
mov QWORD PTR [rdi+79280], rax
movabs rax, 0
mov QWORD PTR [rdi+79288], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79296], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+79304], rax
movabs rax, 0
mov QWORD PTR [rdi+79312], rax
movabs rax, 0
mov QWORD PTR [rdi+79320], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79328], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+79336], rax
movabs rax, 0
mov QWORD PTR [rdi+79344], rax
movabs rax, 0
mov QWORD PTR [rdi+79352], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+79360], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+79368], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+79376], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+79384], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79392], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79400], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79408], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79416], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+79424], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+79432], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+79440], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+79448], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79456], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79464], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79472], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79480], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79488], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79496], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79504], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79512], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79520], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79528], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79536], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79544], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79552], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79560], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79568], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79576], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79584], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79592], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79600], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+79608], rax
movabs rax, 0
mov QWORD PTR [rdi+79616], rax
movabs rax, 0
mov QWORD PTR [rdi+79624], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+79632], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+79640], rax
movabs rax, 0
mov QWORD PTR [rdi+79648], rax
movabs rax, 0
mov QWORD PTR [rdi+79656], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79664], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79672], rax
movabs rax, 0
mov QWORD PTR [rdi+79680], rax
movabs rax, 0
mov QWORD PTR [rdi+79688], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+79696], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+79704], rax
movabs rax, 0
mov QWORD PTR [rdi+79712], rax
movabs rax, 0
mov QWORD PTR [rdi+79720], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79728], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79736], rax
movabs rax, 0
mov QWORD PTR [rdi+79744], rax
movabs rax, 0
mov QWORD PTR [rdi+79752], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79760], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79768], rax
movabs rax, 0
mov QWORD PTR [rdi+79776], rax
movabs rax, 0
mov QWORD PTR [rdi+79784], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79792], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79800], rax
movabs rax, 0
mov QWORD PTR [rdi+79808], rax
movabs rax, 0
mov QWORD PTR [rdi+79816], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79824], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79832], rax
movabs rax, 0
mov QWORD PTR [rdi+79840], rax
movabs rax, 0
mov QWORD PTR [rdi+79848], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79856], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79864], rax
movabs rax, 0
mov QWORD PTR [rdi+79872], rax
movabs rax, 0
mov QWORD PTR [rdi+79880], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+79888], rax
movabs rax, 0
mov QWORD PTR [rdi+79896], rax
movabs rax, 0
mov QWORD PTR [rdi+79904], rax
movabs rax, 0
mov QWORD PTR [rdi+79912], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79920], rax
movabs rax, 0
mov QWORD PTR [rdi+79928], rax
movabs rax, 0
mov QWORD PTR [rdi+79936], rax
movabs rax, 0
mov QWORD PTR [rdi+79944], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+79952], rax
movabs rax, 0
mov QWORD PTR [rdi+79960], rax
movabs rax, 0
mov QWORD PTR [rdi+79968], rax
movabs rax, 0
mov QWORD PTR [rdi+79976], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+79984], rax
movabs rax, 0
mov QWORD PTR [rdi+79992], rax
movabs rax, 0
mov QWORD PTR [rdi+80000], rax
movabs rax, 0
mov QWORD PTR [rdi+80008], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80016], rax
movabs rax, 0
mov QWORD PTR [rdi+80024], rax
movabs rax, 0
mov QWORD PTR [rdi+80032], rax
movabs rax, 0
mov QWORD PTR [rdi+80040], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80048], rax
movabs rax, 0
mov QWORD PTR [rdi+80056], rax
movabs rax, 0
mov QWORD PTR [rdi+80064], rax
movabs rax, 0
mov QWORD PTR [rdi+80072], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80080], rax
movabs rax, 0
mov QWORD PTR [rdi+80088], rax
movabs rax, 0
mov QWORD PTR [rdi+80096], rax
movabs rax, 0
mov QWORD PTR [rdi+80104], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80112], rax
movabs rax, 0
mov QWORD PTR [rdi+80120], rax
movabs rax, 0
mov QWORD PTR [rdi+80128], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+80136], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+80144], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+80152], rax
movabs rax, 0
mov QWORD PTR [rdi+80160], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80168], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80176], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80184], rax
movabs rax, 0
mov QWORD PTR [rdi+80192], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+80200], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+80208], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+80216], rax
movabs rax, 0
mov QWORD PTR [rdi+80224], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80232], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80240], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80248], rax
movabs rax, 0
mov QWORD PTR [rdi+80256], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80264], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80272], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80280], rax
movabs rax, 0
mov QWORD PTR [rdi+80288], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80296], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80304], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80312], rax
movabs rax, 0
mov QWORD PTR [rdi+80320], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80328], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80336], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80344], rax
movabs rax, 0
mov QWORD PTR [rdi+80352], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80360], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80368], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80376], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+80384], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+80392], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+80400], rax
movabs rax, 1970359196712952
mov QWORD PTR [rdi+80408], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80416], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80424], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80432], rax
movabs rax, 2251799813685241
mov QWORD PTR [rdi+80440], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+80448], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+80456], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+80464], rax
movabs rax, 2251765453946864
mov QWORD PTR [rdi+80472], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80480], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80488], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80496], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+80504], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80512], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80520], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80528], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+80536], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80544], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80552], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80560], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+80568], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80576], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80584], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80592], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+80600], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80608], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80616], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80624], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+80632], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+80640], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+80648], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+80656], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+80664], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80672], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80680], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80688], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80696], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+80704], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+80712], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+80720], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+80728], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80736], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80744], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80752], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80760], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80768], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80776], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80784], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80792], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80800], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80808], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80816], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80824], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80832], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80840], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80848], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80856], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80864], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80872], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80880], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+80888], rax
movabs rax, 0
mov QWORD PTR [rdi+80896], rax
movabs rax, 1970359196712952
mov QWORD PTR [rdi+80904], rax
movabs rax, 0
mov QWORD PTR [rdi+80912], rax
movabs rax, 0
mov QWORD PTR [rdi+80920], rax
movabs rax, 0
mov QWORD PTR [rdi+80928], rax
movabs rax, 2251799813685241
mov QWORD PTR [rdi+80936], rax
movabs rax, 0
mov QWORD PTR [rdi+80944], rax
movabs rax, 0
mov QWORD PTR [rdi+80952], rax
movabs rax, 0
mov QWORD PTR [rdi+80960], rax
movabs rax, 2251765453946864
mov QWORD PTR [rdi+80968], rax
movabs rax, 0
mov QWORD PTR [rdi+80976], rax
movabs rax, 0
mov QWORD PTR [rdi+80984], rax
movabs rax, 0
mov QWORD PTR [rdi+80992], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+81000], rax
movabs rax, 0
mov QWORD PTR [rdi+81008], rax
movabs rax, 0
mov QWORD PTR [rdi+81016], rax
movabs rax, 0
mov QWORD PTR [rdi+81024], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+81032], rax
movabs rax, 0
mov QWORD PTR [rdi+81040], rax
movabs rax, 0
mov QWORD PTR [rdi+81048], rax
movabs rax, 0
mov QWORD PTR [rdi+81056], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+81064], rax
movabs rax, 0
mov QWORD PTR [rdi+81072], rax
movabs rax, 0
mov QWORD PTR [rdi+81080], rax
movabs rax, 0
mov QWORD PTR [rdi+81088], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+81096], rax
movabs rax, 0
mov QWORD PTR [rdi+81104], rax
movabs rax, 0
mov QWORD PTR [rdi+81112], rax
movabs rax, 0
mov QWORD PTR [rdi+81120], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+81128], rax
movabs rax, 0
mov QWORD PTR [rdi+81136], rax
movabs rax, 0
mov QWORD PTR [rdi+81144], rax
movabs rax, 0
mov QWORD PTR [rdi+81152], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+81160], rax
movabs rax, 0
mov QWORD PTR [rdi+81168], rax
movabs rax, 0
mov QWORD PTR [rdi+81176], rax
movabs rax, 0
mov QWORD PTR [rdi+81184], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81192], rax
movabs rax, 0
mov QWORD PTR [rdi+81200], rax
movabs rax, 0
mov QWORD PTR [rdi+81208], rax
movabs rax, 0
mov QWORD PTR [rdi+81216], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+81224], rax
movabs rax, 0
mov QWORD PTR [rdi+81232], rax
movabs rax, 0
mov QWORD PTR [rdi+81240], rax
movabs rax, 0
mov QWORD PTR [rdi+81248], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81256], rax
movabs rax, 0
mov QWORD PTR [rdi+81264], rax
movabs rax, 0
mov QWORD PTR [rdi+81272], rax
movabs rax, 0
mov QWORD PTR [rdi+81280], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81288], rax
movabs rax, 0
mov QWORD PTR [rdi+81296], rax
movabs rax, 0
mov QWORD PTR [rdi+81304], rax
movabs rax, 0
mov QWORD PTR [rdi+81312], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81320], rax
movabs rax, 0
mov QWORD PTR [rdi+81328], rax
movabs rax, 0
mov QWORD PTR [rdi+81336], rax
movabs rax, 0
mov QWORD PTR [rdi+81344], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81352], rax
movabs rax, 0
mov QWORD PTR [rdi+81360], rax
movabs rax, 0
mov QWORD PTR [rdi+81368], rax
movabs rax, 0
mov QWORD PTR [rdi+81376], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81384], rax
movabs rax, 0
mov QWORD PTR [rdi+81392], rax
movabs rax, 0
mov QWORD PTR [rdi+81400], rax
movabs rax, 0
mov QWORD PTR [rdi+81408], rax
movabs rax, 0
mov QWORD PTR [rdi+81416], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+81424], rax
movabs rax, 0
mov QWORD PTR [rdi+81432], rax
movabs rax, 0
mov QWORD PTR [rdi+81440], rax
movabs rax, 0
mov QWORD PTR [rdi+81448], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81456], rax
movabs rax, 0
mov QWORD PTR [rdi+81464], rax
movabs rax, 0
mov QWORD PTR [rdi+81472], rax
movabs rax, 0
mov QWORD PTR [rdi+81480], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+81488], rax
movabs rax, 0
mov QWORD PTR [rdi+81496], rax
movabs rax, 0
mov QWORD PTR [rdi+81504], rax
movabs rax, 0
mov QWORD PTR [rdi+81512], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81520], rax
movabs rax, 0
mov QWORD PTR [rdi+81528], rax
movabs rax, 0
mov QWORD PTR [rdi+81536], rax
movabs rax, 0
mov QWORD PTR [rdi+81544], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81552], rax
movabs rax, 0
mov QWORD PTR [rdi+81560], rax
movabs rax, 0
mov QWORD PTR [rdi+81568], rax
movabs rax, 0
mov QWORD PTR [rdi+81576], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81584], rax
movabs rax, 0
mov QWORD PTR [rdi+81592], rax
movabs rax, 0
mov QWORD PTR [rdi+81600], rax
movabs rax, 0
mov QWORD PTR [rdi+81608], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81616], rax
movabs rax, 0
mov QWORD PTR [rdi+81624], rax
movabs rax, 0
mov QWORD PTR [rdi+81632], rax
movabs rax, 0
mov QWORD PTR [rdi+81640], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81648], rax
movabs rax, 0
mov QWORD PTR [rdi+81656], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+81664], rax
movabs rax, 0
mov QWORD PTR [rdi+81672], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+81680], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+81688], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81696], rax
movabs rax, 0
mov QWORD PTR [rdi+81704], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81712], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81720], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+81728], rax
movabs rax, 0
mov QWORD PTR [rdi+81736], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+81744], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+81752], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81760], rax
movabs rax, 0
mov QWORD PTR [rdi+81768], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81776], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81784], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81792], rax
movabs rax, 0
mov QWORD PTR [rdi+81800], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81808], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81816], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81824], rax
movabs rax, 0
mov QWORD PTR [rdi+81832], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81840], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81848], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81856], rax
movabs rax, 0
mov QWORD PTR [rdi+81864], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81872], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81880], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81888], rax
movabs rax, 0
mov QWORD PTR [rdi+81896], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81904], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81912], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+81920], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+81928], rax
movabs rax, 0
mov QWORD PTR [rdi+81936], rax
movabs rax, 0
mov QWORD PTR [rdi+81944], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+81952], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+81960], rax
movabs rax, 0
mov QWORD PTR [rdi+81968], rax
movabs rax, 0
mov QWORD PTR [rdi+81976], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+81984], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+81992], rax
movabs rax, 0
mov QWORD PTR [rdi+82000], rax
movabs rax, 0
mov QWORD PTR [rdi+82008], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82016], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82024], rax
movabs rax, 0
mov QWORD PTR [rdi+82032], rax
movabs rax, 0
mov QWORD PTR [rdi+82040], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82048], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82056], rax
movabs rax, 0
mov QWORD PTR [rdi+82064], rax
movabs rax, 0
mov QWORD PTR [rdi+82072], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82080], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82088], rax
movabs rax, 0
mov QWORD PTR [rdi+82096], rax
movabs rax, 0
mov QWORD PTR [rdi+82104], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82112], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82120], rax
movabs rax, 0
mov QWORD PTR [rdi+82128], rax
movabs rax, 0
mov QWORD PTR [rdi+82136], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82144], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82152], rax
movabs rax, 0
mov QWORD PTR [rdi+82160], rax
movabs rax, 0
mov QWORD PTR [rdi+82168], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+82176], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+82184], rax
movabs rax, 0
mov QWORD PTR [rdi+82192], rax
movabs rax, 0
mov QWORD PTR [rdi+82200], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82208], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82216], rax
movabs rax, 0
mov QWORD PTR [rdi+82224], rax
movabs rax, 0
mov QWORD PTR [rdi+82232], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+82240], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+82248], rax
movabs rax, 0
mov QWORD PTR [rdi+82256], rax
movabs rax, 0
mov QWORD PTR [rdi+82264], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82272], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82280], rax
movabs rax, 0
mov QWORD PTR [rdi+82288], rax
movabs rax, 0
mov QWORD PTR [rdi+82296], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82304], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82312], rax
movabs rax, 0
mov QWORD PTR [rdi+82320], rax
movabs rax, 0
mov QWORD PTR [rdi+82328], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82336], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82344], rax
movabs rax, 0
mov QWORD PTR [rdi+82352], rax
movabs rax, 0
mov QWORD PTR [rdi+82360], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82368], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82376], rax
movabs rax, 0
mov QWORD PTR [rdi+82384], rax
movabs rax, 0
mov QWORD PTR [rdi+82392], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82400], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82408], rax
movabs rax, 0
mov QWORD PTR [rdi+82416], rax
movabs rax, 0
mov QWORD PTR [rdi+82424], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+82432], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+82440], rax
movabs rax, 0
mov QWORD PTR [rdi+82448], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+82456], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82464], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82472], rax
movabs rax, 0
mov QWORD PTR [rdi+82480], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82488], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+82496], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+82504], rax
movabs rax, 0
mov QWORD PTR [rdi+82512], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+82520], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82528], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82536], rax
movabs rax, 0
mov QWORD PTR [rdi+82544], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82552], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82560], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82568], rax
movabs rax, 0
mov QWORD PTR [rdi+82576], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82584], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82592], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82600], rax
movabs rax, 0
mov QWORD PTR [rdi+82608], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82616], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82624], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82632], rax
movabs rax, 0
mov QWORD PTR [rdi+82640], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82648], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82656], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82664], rax
movabs rax, 0
mov QWORD PTR [rdi+82672], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82680], rax
movabs rax, 0
mov QWORD PTR [rdi+82688], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+82696], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+82704], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+82712], rax
movabs rax, 0
mov QWORD PTR [rdi+82720], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82728], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82736], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82744], rax
movabs rax, 0
mov QWORD PTR [rdi+82752], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+82760], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+82768], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+82776], rax
movabs rax, 0
mov QWORD PTR [rdi+82784], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82792], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82800], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82808], rax
movabs rax, 0
mov QWORD PTR [rdi+82816], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82824], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82832], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82840], rax
movabs rax, 0
mov QWORD PTR [rdi+82848], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82856], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82864], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82872], rax
movabs rax, 0
mov QWORD PTR [rdi+82880], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82888], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82896], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82904], rax
movabs rax, 0
mov QWORD PTR [rdi+82912], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82920], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82928], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+82936], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+82944], rax
movabs rax, 0
mov QWORD PTR [rdi+82952], rax
movabs rax, 0
mov QWORD PTR [rdi+82960], rax
movabs rax, 0
mov QWORD PTR [rdi+82968], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+82976], rax
movabs rax, 0
mov QWORD PTR [rdi+82984], rax
movabs rax, 0
mov QWORD PTR [rdi+82992], rax
movabs rax, 0
mov QWORD PTR [rdi+83000], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+83008], rax
movabs rax, 0
mov QWORD PTR [rdi+83016], rax
movabs rax, 0
mov QWORD PTR [rdi+83024], rax
movabs rax, 0
mov QWORD PTR [rdi+83032], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83040], rax
movabs rax, 0
mov QWORD PTR [rdi+83048], rax
movabs rax, 0
mov QWORD PTR [rdi+83056], rax
movabs rax, 0
mov QWORD PTR [rdi+83064], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83072], rax
movabs rax, 0
mov QWORD PTR [rdi+83080], rax
movabs rax, 0
mov QWORD PTR [rdi+83088], rax
movabs rax, 0
mov QWORD PTR [rdi+83096], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83104], rax
movabs rax, 0
mov QWORD PTR [rdi+83112], rax
movabs rax, 0
mov QWORD PTR [rdi+83120], rax
movabs rax, 0
mov QWORD PTR [rdi+83128], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83136], rax
movabs rax, 0
mov QWORD PTR [rdi+83144], rax
movabs rax, 0
mov QWORD PTR [rdi+83152], rax
movabs rax, 0
mov QWORD PTR [rdi+83160], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83168], rax
movabs rax, 0
mov QWORD PTR [rdi+83176], rax
movabs rax, 0
mov QWORD PTR [rdi+83184], rax
movabs rax, 0
mov QWORD PTR [rdi+83192], rax
movabs rax, 0
mov QWORD PTR [rdi+83200], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+83208], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+83216], rax
movabs rax, 1970359196712952
mov QWORD PTR [rdi+83224], rax
movabs rax, 0
mov QWORD PTR [rdi+83232], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83240], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83248], rax
movabs rax, 2251799813685241
mov QWORD PTR [rdi+83256], rax
movabs rax, 0
mov QWORD PTR [rdi+83264], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+83272], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+83280], rax
movabs rax, 2251765453946864
mov QWORD PTR [rdi+83288], rax
movabs rax, 0
mov QWORD PTR [rdi+83296], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83304], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83312], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+83320], rax
movabs rax, 0
mov QWORD PTR [rdi+83328], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83336], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83344], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+83352], rax
movabs rax, 0
mov QWORD PTR [rdi+83360], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83368], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83376], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+83384], rax
movabs rax, 0
mov QWORD PTR [rdi+83392], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83400], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83408], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+83416], rax
movabs rax, 0
mov QWORD PTR [rdi+83424], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83432], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83440], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+83448], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+83456], rax
movabs rax, 1970359196712952
mov QWORD PTR [rdi+83464], rax
movabs rax, 0
mov QWORD PTR [rdi+83472], rax
movabs rax, 0
mov QWORD PTR [rdi+83480], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83488], rax
movabs rax, 2251799813685241
mov QWORD PTR [rdi+83496], rax
movabs rax, 0
mov QWORD PTR [rdi+83504], rax
movabs rax, 0
mov QWORD PTR [rdi+83512], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+83520], rax
movabs rax, 2251765453946864
mov QWORD PTR [rdi+83528], rax
movabs rax, 0
mov QWORD PTR [rdi+83536], rax
movabs rax, 0
mov QWORD PTR [rdi+83544], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83552], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+83560], rax
movabs rax, 0
mov QWORD PTR [rdi+83568], rax
movabs rax, 0
mov QWORD PTR [rdi+83576], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83584], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+83592], rax
movabs rax, 0
mov QWORD PTR [rdi+83600], rax
movabs rax, 0
mov QWORD PTR [rdi+83608], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83616], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+83624], rax
movabs rax, 0
mov QWORD PTR [rdi+83632], rax
movabs rax, 0
mov QWORD PTR [rdi+83640], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83648], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+83656], rax
movabs rax, 0
mov QWORD PTR [rdi+83664], rax
movabs rax, 0
mov QWORD PTR [rdi+83672], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+83680], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+83688], rax
movabs rax, 0
mov QWORD PTR [rdi+83696], rax
movabs rax, 0
mov QWORD PTR [rdi+83704], rax
movabs rax, 0
mov QWORD PTR [rdi+83712], rax
movabs rax, 0
mov QWORD PTR [rdi+83720], rax
movabs rax, 0
mov QWORD PTR [rdi+83728], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+83736], rax
movabs rax, 0
mov QWORD PTR [rdi+83744], rax
movabs rax, 0
mov QWORD PTR [rdi+83752], rax
movabs rax, 0
mov QWORD PTR [rdi+83760], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+83768], rax
movabs rax, 0
mov QWORD PTR [rdi+83776], rax
movabs rax, 0
mov QWORD PTR [rdi+83784], rax
movabs rax, 0
mov QWORD PTR [rdi+83792], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+83800], rax
movabs rax, 0
mov QWORD PTR [rdi+83808], rax
movabs rax, 0
mov QWORD PTR [rdi+83816], rax
movabs rax, 0
mov QWORD PTR [rdi+83824], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+83832], rax
movabs rax, 0
mov QWORD PTR [rdi+83840], rax
movabs rax, 0
mov QWORD PTR [rdi+83848], rax
movabs rax, 0
mov QWORD PTR [rdi+83856], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+83864], rax
movabs rax, 0
mov QWORD PTR [rdi+83872], rax
movabs rax, 0
mov QWORD PTR [rdi+83880], rax
movabs rax, 0
mov QWORD PTR [rdi+83888], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+83896], rax
movabs rax, 0
mov QWORD PTR [rdi+83904], rax
movabs rax, 0
mov QWORD PTR [rdi+83912], rax
movabs rax, 0
mov QWORD PTR [rdi+83920], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+83928], rax
movabs rax, 0
mov QWORD PTR [rdi+83936], rax
movabs rax, 0
mov QWORD PTR [rdi+83944], rax
movabs rax, 0
mov QWORD PTR [rdi+83952], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+83960], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+83968], rax
movabs rax, 0
mov QWORD PTR [rdi+83976], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+83984], rax
movabs rax, 0
mov QWORD PTR [rdi+83992], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84000], rax
movabs rax, 0
mov QWORD PTR [rdi+84008], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84016], rax
movabs rax, 0
mov QWORD PTR [rdi+84024], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+84032], rax
movabs rax, 0
mov QWORD PTR [rdi+84040], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+84048], rax
movabs rax, 0
mov QWORD PTR [rdi+84056], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84064], rax
movabs rax, 0
mov QWORD PTR [rdi+84072], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84080], rax
movabs rax, 0
mov QWORD PTR [rdi+84088], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84096], rax
movabs rax, 0
mov QWORD PTR [rdi+84104], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84112], rax
movabs rax, 0
mov QWORD PTR [rdi+84120], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84128], rax
movabs rax, 0
mov QWORD PTR [rdi+84136], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84144], rax
movabs rax, 0
mov QWORD PTR [rdi+84152], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84160], rax
movabs rax, 0
mov QWORD PTR [rdi+84168], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84176], rax
movabs rax, 0
mov QWORD PTR [rdi+84184], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84192], rax
movabs rax, 0
mov QWORD PTR [rdi+84200], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84208], rax
movabs rax, 0
mov QWORD PTR [rdi+84216], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+84224], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+84232], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+84240], rax
movabs rax, 0
mov QWORD PTR [rdi+84248], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84256], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84264], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84272], rax
movabs rax, 0
mov QWORD PTR [rdi+84280], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+84288], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+84296], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+84304], rax
movabs rax, 0
mov QWORD PTR [rdi+84312], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84320], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84328], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84336], rax
movabs rax, 0
mov QWORD PTR [rdi+84344], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84352], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84360], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84368], rax
movabs rax, 0
mov QWORD PTR [rdi+84376], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84384], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84392], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84400], rax
movabs rax, 0
mov QWORD PTR [rdi+84408], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84416], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84424], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84432], rax
movabs rax, 0
mov QWORD PTR [rdi+84440], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84448], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84456], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84464], rax
movabs rax, 0
mov QWORD PTR [rdi+84472], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+84480], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+84488], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+84496], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+84504], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84512], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84520], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84528], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+84536], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+84544], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+84552], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+84560], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+84568], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84576], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84584], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84592], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+84600], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84608], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84616], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84624], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+84632], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84640], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84648], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84656], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+84664], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84672], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84680], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84688], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+84696], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84704], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84712], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84720], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+84728], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+84736], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+84744], rax
movabs rax, 0
mov QWORD PTR [rdi+84752], rax
movabs rax, 0
mov QWORD PTR [rdi+84760], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84768], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84776], rax
movabs rax, 0
mov QWORD PTR [rdi+84784], rax
movabs rax, 0
mov QWORD PTR [rdi+84792], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+84800], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+84808], rax
movabs rax, 0
mov QWORD PTR [rdi+84816], rax
movabs rax, 0
mov QWORD PTR [rdi+84824], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84832], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84840], rax
movabs rax, 0
mov QWORD PTR [rdi+84848], rax
movabs rax, 0
mov QWORD PTR [rdi+84856], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84864], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84872], rax
movabs rax, 0
mov QWORD PTR [rdi+84880], rax
movabs rax, 0
mov QWORD PTR [rdi+84888], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84896], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84904], rax
movabs rax, 0
mov QWORD PTR [rdi+84912], rax
movabs rax, 0
mov QWORD PTR [rdi+84920], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84928], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84936], rax
movabs rax, 0
mov QWORD PTR [rdi+84944], rax
movabs rax, 0
mov QWORD PTR [rdi+84952], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84960], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+84968], rax
movabs rax, 0
mov QWORD PTR [rdi+84976], rax
movabs rax, 0
mov QWORD PTR [rdi+84984], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+84992], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+85000], rax
movabs rax, 0
mov QWORD PTR [rdi+85008], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+85016], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85024], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85032], rax
movabs rax, 0
mov QWORD PTR [rdi+85040], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85048], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+85056], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+85064], rax
movabs rax, 0
mov QWORD PTR [rdi+85072], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+85080], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85088], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85096], rax
movabs rax, 0
mov QWORD PTR [rdi+85104], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85112], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85120], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85128], rax
movabs rax, 0
mov QWORD PTR [rdi+85136], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85144], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85152], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85160], rax
movabs rax, 0
mov QWORD PTR [rdi+85168], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85176], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85184], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85192], rax
movabs rax, 0
mov QWORD PTR [rdi+85200], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85208], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85216], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85224], rax
movabs rax, 0
mov QWORD PTR [rdi+85232], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85240], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+85248], rax
movabs rax, 0
mov QWORD PTR [rdi+85256], rax
movabs rax, 0
mov QWORD PTR [rdi+85264], rax
movabs rax, 0
mov QWORD PTR [rdi+85272], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85280], rax
movabs rax, 0
mov QWORD PTR [rdi+85288], rax
movabs rax, 0
mov QWORD PTR [rdi+85296], rax
movabs rax, 0
mov QWORD PTR [rdi+85304], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+85312], rax
movabs rax, 0
mov QWORD PTR [rdi+85320], rax
movabs rax, 0
mov QWORD PTR [rdi+85328], rax
movabs rax, 0
mov QWORD PTR [rdi+85336], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85344], rax
movabs rax, 0
mov QWORD PTR [rdi+85352], rax
movabs rax, 0
mov QWORD PTR [rdi+85360], rax
movabs rax, 0
mov QWORD PTR [rdi+85368], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85376], rax
movabs rax, 0
mov QWORD PTR [rdi+85384], rax
movabs rax, 0
mov QWORD PTR [rdi+85392], rax
movabs rax, 0
mov QWORD PTR [rdi+85400], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85408], rax
movabs rax, 0
mov QWORD PTR [rdi+85416], rax
movabs rax, 0
mov QWORD PTR [rdi+85424], rax
movabs rax, 0
mov QWORD PTR [rdi+85432], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85440], rax
movabs rax, 0
mov QWORD PTR [rdi+85448], rax
movabs rax, 0
mov QWORD PTR [rdi+85456], rax
movabs rax, 0
mov QWORD PTR [rdi+85464], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85472], rax
movabs rax, 0
mov QWORD PTR [rdi+85480], rax
movabs rax, 0
mov QWORD PTR [rdi+85488], rax
movabs rax, 0
mov QWORD PTR [rdi+85496], rax
movabs rax, 0
mov QWORD PTR [rdi+85504], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+85512], rax
movabs rax, 1125917086711804
mov QWORD PTR [rdi+85520], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+85528], rax
movabs rax, 0
mov QWORD PTR [rdi+85536], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85544], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85552], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85560], rax
movabs rax, 0
mov QWORD PTR [rdi+85568], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+85576], rax
movabs rax, 1125882726973432
mov QWORD PTR [rdi+85584], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+85592], rax
movabs rax, 0
mov QWORD PTR [rdi+85600], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85608], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85616], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85624], rax
movabs rax, 0
mov QWORD PTR [rdi+85632], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85640], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85648], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85656], rax
movabs rax, 0
mov QWORD PTR [rdi+85664], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85672], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85680], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85688], rax
movabs rax, 0
mov QWORD PTR [rdi+85696], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85704], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85712], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85720], rax
movabs rax, 0
mov QWORD PTR [rdi+85728], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85736], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85744], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85752], rax
movabs rax, 1125917086711804
mov QWORD PTR [rdi+85760], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+85768], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+85776], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+85784], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85792], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85800], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85808], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85816], rax
movabs rax, 1125882726973432
mov QWORD PTR [rdi+85824], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+85832], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+85840], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+85848], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85856], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85864], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85872], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85880], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85888], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85896], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85904], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85912], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85920], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85928], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85936], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85944], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85952], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85960], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85968], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+85976], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+85984], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+85992], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86000], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86008], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+86016], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+86024], rax
movabs rax, 1125917086711804
mov QWORD PTR [rdi+86032], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+86040], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86048], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86056], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86064], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86072], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+86080], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+86088], rax
movabs rax, 1125882726973432
mov QWORD PTR [rdi+86096], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+86104], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86112], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86120], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86128], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86136], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86144], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86152], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86160], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86168], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86176], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86184], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86192], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86200], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86208], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86216], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86224], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86232], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86240], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86248], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86256], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86264], rax
movabs rax, 1125917086711804
mov QWORD PTR [rdi+86272], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+86280], rax
movabs rax, 1970359196712952
mov QWORD PTR [rdi+86288], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+86296], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86304], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86312], rax
movabs rax, 2251799813685241
mov QWORD PTR [rdi+86320], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86328], rax
movabs rax, 1125882726973432
mov QWORD PTR [rdi+86336], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+86344], rax
movabs rax, 2251765453946864
mov QWORD PTR [rdi+86352], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+86360], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86368], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86376], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86384], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86392], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86400], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86408], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86416], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86424], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86432], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86440], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86448], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86456], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86464], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86472], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86480], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86488], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+86496], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86504], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86512], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86520], rax
movabs rax, 1970359196712952
mov QWORD PTR [rdi+86528], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+86536], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+86544], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+86552], rax
movabs rax, 2251799813685241
mov QWORD PTR [rdi+86560], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86568], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86576], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86584], rax
movabs rax, 2251765453946864
mov QWORD PTR [rdi+86592], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+86600], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+86608], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+86616], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86624], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86632], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86640], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86648], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86656], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86664], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86672], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86680], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86688], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86696], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86704], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86712], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86720], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86728], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86736], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86744], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86752], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86760], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86768], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86776], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+86784], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+86792], rax
movabs rax, 1970359196712952
mov QWORD PTR [rdi+86800], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+86808], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86816], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86824], rax
movabs rax, 2251799813685241
mov QWORD PTR [rdi+86832], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86840], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+86848], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+86856], rax
movabs rax, 2251765453946864
mov QWORD PTR [rdi+86864], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+86872], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86880], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86888], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86896], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86904], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86912], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86920], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86928], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86936], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86944], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86952], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86960], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86968], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+86976], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+86984], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+86992], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87000], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87008], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87016], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+87024], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87032], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+87040], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+87048], rax
movabs rax, 0
mov QWORD PTR [rdi+87056], rax
movabs rax, 0
mov QWORD PTR [rdi+87064], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87072], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87080], rax
movabs rax, 0
mov QWORD PTR [rdi+87088], rax
movabs rax, 0
mov QWORD PTR [rdi+87096], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+87104], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+87112], rax
movabs rax, 0
mov QWORD PTR [rdi+87120], rax
movabs rax, 0
mov QWORD PTR [rdi+87128], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87136], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87144], rax
movabs rax, 0
mov QWORD PTR [rdi+87152], rax
movabs rax, 0
mov QWORD PTR [rdi+87160], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87168], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87176], rax
movabs rax, 0
mov QWORD PTR [rdi+87184], rax
movabs rax, 0
mov QWORD PTR [rdi+87192], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87200], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87208], rax
movabs rax, 0
mov QWORD PTR [rdi+87216], rax
movabs rax, 0
mov QWORD PTR [rdi+87224], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87232], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87240], rax
movabs rax, 0
mov QWORD PTR [rdi+87248], rax
movabs rax, 0
mov QWORD PTR [rdi+87256], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87264], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87272], rax
movabs rax, 0
mov QWORD PTR [rdi+87280], rax
movabs rax, 0
mov QWORD PTR [rdi+87288], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+87296], rax
movabs rax, 0
mov QWORD PTR [rdi+87304], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+87312], rax
movabs rax, 1125917086711804
mov QWORD PTR [rdi+87320], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87328], rax
movabs rax, 0
mov QWORD PTR [rdi+87336], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87344], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87352], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+87360], rax
movabs rax, 0
mov QWORD PTR [rdi+87368], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+87376], rax
movabs rax, 1125882726973432
mov QWORD PTR [rdi+87384], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87392], rax
movabs rax, 0
mov QWORD PTR [rdi+87400], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87408], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87416], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87424], rax
movabs rax, 0
mov QWORD PTR [rdi+87432], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87440], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87448], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87456], rax
movabs rax, 0
mov QWORD PTR [rdi+87464], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87472], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87480], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87488], rax
movabs rax, 0
mov QWORD PTR [rdi+87496], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87504], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87512], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87520], rax
movabs rax, 0
mov QWORD PTR [rdi+87528], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87536], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87544], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+87552], rax
movabs rax, 1125917086711804
mov QWORD PTR [rdi+87560], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+87568], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+87576], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87584], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87592], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87600], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87608], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+87616], rax
movabs rax, 1125882726973432
mov QWORD PTR [rdi+87624], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+87632], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+87640], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87648], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87656], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87664], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87672], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87680], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87688], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87696], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87704], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87712], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87720], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87728], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87736], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87744], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87752], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87760], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87768], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87776], rax
movabs rax, 1125899906842620
mov QWORD PTR [rdi+87784], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87792], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+87800], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+87808], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+87816], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+87824], rax
movabs rax, 0
mov QWORD PTR [rdi+87832], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87840], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87848], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87856], rax
movabs rax, 0
mov QWORD PTR [rdi+87864], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+87872], rax
movabs rax, 1970299067170804
mov QWORD PTR [rdi+87880], rax
movabs rax, 1970299067170804
mov QWORD PTR [rdi+87888], rax
movabs rax, 0
mov QWORD PTR [rdi+87896], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87904], rax
movabs rax, 1688849860263929
mov QWORD PTR [rdi+87912], rax
movabs rax, 1688849860263929
mov QWORD PTR [rdi+87920], rax
movabs rax, 0
mov QWORD PTR [rdi+87928], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87936], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87944], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87952], rax
movabs rax, 0
mov QWORD PTR [rdi+87960], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87968], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87976], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+87984], rax
movabs rax, 0
mov QWORD PTR [rdi+87992], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88000], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88008], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88016], rax
movabs rax, 0
mov QWORD PTR [rdi+88024], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88032], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88040], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88048], rax
movabs rax, 0
mov QWORD PTR [rdi+88056], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+88064], rax
movabs rax, 0
mov QWORD PTR [rdi+88072], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+88080], rax
movabs rax, 0
mov QWORD PTR [rdi+88088], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88096], rax
movabs rax, 0
mov QWORD PTR [rdi+88104], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88112], rax
movabs rax, 0
mov QWORD PTR [rdi+88120], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+88128], rax
movabs rax, 0
mov QWORD PTR [rdi+88136], rax
movabs rax, 1688824090460148
mov QWORD PTR [rdi+88144], rax
movabs rax, 0
mov QWORD PTR [rdi+88152], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88160], rax
movabs rax, 0
mov QWORD PTR [rdi+88168], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88176], rax
movabs rax, 0
mov QWORD PTR [rdi+88184], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88192], rax
movabs rax, 0
mov QWORD PTR [rdi+88200], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88208], rax
movabs rax, 0
mov QWORD PTR [rdi+88216], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88224], rax
movabs rax, 0
mov QWORD PTR [rdi+88232], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88240], rax
movabs rax, 0
mov QWORD PTR [rdi+88248], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88256], rax
movabs rax, 0
mov QWORD PTR [rdi+88264], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88272], rax
movabs rax, 0
mov QWORD PTR [rdi+88280], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88288], rax
movabs rax, 0
mov QWORD PTR [rdi+88296], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88304], rax
movabs rax, 0
mov QWORD PTR [rdi+88312], rax
movabs rax, 0
mov QWORD PTR [rdi+88320], rax
movabs rax, 1407396358389755
mov QWORD PTR [rdi+88328], rax
movabs rax, 0
mov QWORD PTR [rdi+88336], rax
movabs rax, 0
mov QWORD PTR [rdi+88344], rax
movabs rax, 0
mov QWORD PTR [rdi+88352], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88360], rax
movabs rax, 0
mov QWORD PTR [rdi+88368], rax
movabs rax, 0
mov QWORD PTR [rdi+88376], rax
movabs rax, 0
mov QWORD PTR [rdi+88384], rax
movabs rax, 1407353408716790
mov QWORD PTR [rdi+88392], rax
movabs rax, 0
mov QWORD PTR [rdi+88400], rax
movabs rax, 0
mov QWORD PTR [rdi+88408], rax
movabs rax, 0
mov QWORD PTR [rdi+88416], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88424], rax
movabs rax, 0
mov QWORD PTR [rdi+88432], rax
movabs rax, 0
mov QWORD PTR [rdi+88440], rax
movabs rax, 0
mov QWORD PTR [rdi+88448], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88456], rax
movabs rax, 0
mov QWORD PTR [rdi+88464], rax
movabs rax, 0
mov QWORD PTR [rdi+88472], rax
movabs rax, 0
mov QWORD PTR [rdi+88480], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88488], rax
movabs rax, 0
mov QWORD PTR [rdi+88496], rax
movabs rax, 0
mov QWORD PTR [rdi+88504], rax
movabs rax, 0
mov QWORD PTR [rdi+88512], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88520], rax
movabs rax, 0
mov QWORD PTR [rdi+88528], rax
movabs rax, 0
mov QWORD PTR [rdi+88536], rax
movabs rax, 0
mov QWORD PTR [rdi+88544], rax
movabs rax, 1407374883553275
mov QWORD PTR [rdi+88552], rax
movabs rax, 0
mov QWORD PTR [rdi+88560], rax
movabs rax, 0
mov QWORD PTR [rdi+88568], rax
movabs rax, 0
mov QWORD PTR [rdi+88576], rax
movabs rax, 0
mov QWORD PTR [rdi+88584], rax
movabs rax, 1688875630067706
mov QWORD PTR [rdi+88592], rax
movabs rax, 0
mov QWORD PTR [rdi+88600], rax
movabs rax, 0
mov QWORD PTR [rdi+88608], rax
movabs rax, 0
mov QWORD PTR [rdi+88616], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88624], rax
movabs rax, 0
mov QWORD PTR [rdi+88632], rax
movabs rax, 0
mov QWORD PTR [rdi+88640], rax
movabs rax, 0
mov QWORD PTR [rdi+88648], rax
movabs rax, 1970299067170804
mov QWORD PTR [rdi+88656], rax
movabs rax, 0
mov QWORD PTR [rdi+88664], rax
movabs rax, 0
mov QWORD PTR [rdi+88672], rax
movabs rax, 0
mov QWORD PTR [rdi+88680], rax
movabs rax, 1688849860263929
mov QWORD PTR [rdi+88688], rax
movabs rax, 0
mov QWORD PTR [rdi+88696], rax
movabs rax, 0
mov QWORD PTR [rdi+88704], rax
movabs rax, 0
mov QWORD PTR [rdi+88712], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88720], rax
movabs rax, 0
mov QWORD PTR [rdi+88728], rax
movabs rax, 0
mov QWORD PTR [rdi+88736], rax
movabs rax, 0
mov QWORD PTR [rdi+88744], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88752], rax
movabs rax, 0
mov QWORD PTR [rdi+88760], rax
movabs rax, 0
mov QWORD PTR [rdi+88768], rax
movabs rax, 0
mov QWORD PTR [rdi+88776], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88784], rax
movabs rax, 0
mov QWORD PTR [rdi+88792], rax
movabs rax, 0
mov QWORD PTR [rdi+88800], rax
movabs rax, 0
mov QWORD PTR [rdi+88808], rax
movabs rax, 1688849860263930
mov QWORD PTR [rdi+88816], rax
movabs rax, 0
mov QWORD PTR [rdi+88824], rax
movabs rax, 1
mov QWORD PTR [rdi+8192], rax
xor eax, eax
mov QWORD PTR [rdi+8200], rax
xor eax, eax
mov QWORD PTR [rdi+8208], rax
xor eax, eax
mov QWORD PTR [rdi+8216], rax
xor eax, eax
mov QWORD PTR [rdi+8224], rax
xor eax, eax
mov QWORD PTR [rdi+8232], rax
xor eax, eax
mov QWORD PTR [rdi+8240], rax
xor eax, eax
mov QWORD PTR [rdi+8248], rax
movabs rax, 2147483648
mov QWORD PTR [rdi+8256], rax
movabs rax, 140737488355328
mov QWORD PTR [rdi+8264], rax
movabs rax, 281472829227007
mov QWORD PTR [rdi+8272], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+8280], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+8288], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+8296], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+8304], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+8312], rax
xor eax, eax
mov QWORD PTR [rdi+8384], rax
xor eax, eax
mov QWORD PTR [rdi+8392], rax
xor eax, eax
mov QWORD PTR [rdi+8400], rax
xor eax, eax
mov QWORD PTR [rdi+8408], rax
xor eax, eax
mov QWORD PTR [rdi+8416], rax
xor eax, eax
mov QWORD PTR [rdi+8424], rax
xor eax, eax
mov QWORD PTR [rdi+8432], rax
xor eax, eax
mov QWORD PTR [rdi+8440], rax
mov r8, QWORD PTR [rdi+1552]
mov r9, QWORD PTR [rdi+1560]
mov r11, QWORD PTR [rdi+1568]
mov r12, QWORD PTR [rdi+1576]
mov r13, QWORD PTR [rdi+1584]
mov r14, QWORD PTR [rdi+1592]
shrd r8, r9, 1
shrd r9, r11, 1
shrd r11, r12, 1
shrd r12, r13, 1
shrd r13, r14, 1
shr r14, 1
sub r9, 1
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
mov rax, 1
shl rax, 63
add r14, rax
mov QWORD PTR [rdi+8320], r8
mov QWORD PTR [rdi+8328], r9
mov QWORD PTR [rdi+8336], r11
mov QWORD PTR [rdi+8344], r12
mov QWORD PTR [rdi+8352], r13
mov QWORD PTR [rdi+8360], r14
mov eax, 13
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+2240], 229
vpsllq ymm0, ymm0, 1
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2240], 224
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+2272], 229
vpsllq ymm1, ymm1, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2272], 224
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+2304], 229
vpsllq ymm2, ymm2, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2304], 224
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+2336], 229
vpsllq ymm3, ymm3, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2336], 224
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+2368], 229
vpsllq ymm4, ymm4, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2368], 224
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+2400], 229
vpsllq ymm5, ymm5, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2400], 224
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+2432], 229
vpsllq ymm6, ymm6, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2432], 224
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+2464], 229
vpsllq ymm7, ymm7, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2464], 224
vpaddq ymm7, ymm7, ymm30
vmovdqa64 ymm8, ymm0
vmovdqa64 ymm9, ymm1
vmovdqa64 ymm10, ymm2
vmovdqa64 ymm11, ymm3
vmovdqa64 ymm12, ymm4
vmovdqa64 ymm13, ymm5
vmovdqa64 ymm14, ymm6
vmovdqa64 ymm15, ymm7
call 54f
vmovdqu64 YMMWORD PTR [rdi+13568], ymm0
vmovdqu64 YMMWORD PTR [rdi+13600], ymm1
vmovdqu64 YMMWORD PTR [rdi+13632], ymm2
vmovdqu64 YMMWORD PTR [rdi+13664], ymm3
vmovdqu64 YMMWORD PTR [rdi+13696], ymm4
vmovdqu64 YMMWORD PTR [rdi+13728], ymm5
vmovdqu64 YMMWORD PTR [rdi+13760], ymm6
vmovdqu64 YMMWORD PTR [rdi+13792], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+13568], 228
vmovdqa64 ymm31, ymm0
vpsllq ymm31, ymm31, 1
vpaddq ymm0, ymm0, ymm31
mov eax, 12
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13568], 196
vpaddq ymm0, ymm0, ymm30
mov eax, 10
kmovw k3, eax
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8192]
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+78848]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+13600], 228
vmovdqa64 ymm31, ymm1
vpsllq ymm31, ymm31, 1
vpaddq ymm1, ymm1, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13600], 196
vpaddq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+78880]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+13632], 228
vmovdqa64 ymm31, ymm2
vpsllq ymm31, ymm31, 1
vpaddq ymm2, ymm2, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13632], 196
vpaddq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+78912]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+13664], 228
vmovdqa64 ymm31, ymm3
vpsllq ymm31, ymm31, 1
vpaddq ymm3, ymm3, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13664], 196
vpaddq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+78944]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+13696], 228
vmovdqa64 ymm31, ymm4
vpsllq ymm31, ymm31, 1
vpaddq ymm4, ymm4, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13696], 196
vpaddq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+78976]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+13728], 228
vmovdqa64 ymm31, ymm5
vpsllq ymm31, ymm31, 1
vpaddq ymm5, ymm5, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13728], 196
vpaddq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+79008]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+13760], 228
vmovdqa64 ymm31, ymm6
vpsllq ymm31, ymm31, 1
vpaddq ymm6, ymm6, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13760], 196
vpaddq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+79040]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+13792], 228
vmovdqa64 ymm31, ymm7
vpsllq ymm31, ymm31, 1
vpaddq ymm7, ymm7, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13792], 196
vpaddq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+79072]
mov eax, 9
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+2240], 228
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13568], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13568], 196
vpaddq ymm8, ymm8, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8192]
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+78848]
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+2272], 228
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13600], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13600], 196
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+78880]
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+2304], 228
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13632], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13632], 196
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+78912]
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+2336], 228
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13664], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13664], 196
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+78944]
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+2368], 228
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13696], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13696], 196
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+78976]
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+2400], 228
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13728], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13728], 196
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+79008]
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+2432], 228
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13760], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13760], 196
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+79040]
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+2464], 228
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13792], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13792], 196
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+79072]
call 54f
vmovdqu64 YMMWORD PTR [rdi+13824], ymm0
vmovdqu64 YMMWORD PTR [rdi+13856], ymm1
vmovdqu64 YMMWORD PTR [rdi+13888], ymm2
vmovdqu64 YMMWORD PTR [rdi+13920], ymm3
vmovdqu64 YMMWORD PTR [rdi+13952], ymm4
vmovdqu64 YMMWORD PTR [rdi+13984], ymm5
vmovdqu64 YMMWORD PTR [rdi+14016], ymm6
vmovdqu64 YMMWORD PTR [rdi+14048], ymm7
mov eax, 13
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+13824], 228
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13568], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13824], 229
vpsubq ymm0, ymm0, ymm30
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8192]
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+79104]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+13856], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13600], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13856], 229
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+79136]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+13888], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13632], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13888], 229
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+79168]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+13920], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13664], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13920], 229
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+79200]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+13952], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13696], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13952], 229
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+79232]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+13984], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13728], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13984], 229
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+79264]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+14016], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13760], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+14016], 229
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+79296]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+14048], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13792], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+14048], 229
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+79328]
vpermq ymm8, ymm0, 224
vpermq ymm9, ymm1, 224
vpermq ymm10, ymm2, 224
vpermq ymm11, ymm3, 224
vpermq ymm12, ymm4, 224
vpermq ymm13, ymm5, 224
vpermq ymm14, ymm6, 224
vpermq ymm15, ymm7, 224
call 54f
vmovdqu64 YMMWORD PTR [rdi+14080], ymm0
vmovdqu64 YMMWORD PTR [rdi+14112], ymm1
vmovdqu64 YMMWORD PTR [rdi+14144], ymm2
vmovdqu64 YMMWORD PTR [rdi+14176], ymm3
vmovdqu64 YMMWORD PTR [rdi+14208], ymm4
vmovdqu64 YMMWORD PTR [rdi+14240], ymm5
vmovdqu64 YMMWORD PTR [rdi+14272], ymm6
vmovdqu64 YMMWORD PTR [rdi+14304], ymm7
mov eax, 1
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+14080], 228
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2240], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 2
vpsllq ymm31, ymm31, 3
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14080], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+13824], 164
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13824], 228
vpsubq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+14112], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2272], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 2
vpsllq ymm31, ymm31, 3
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14112], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+13856], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13856], 228
vpsubq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+14144], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2304], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 2
vpsllq ymm31, ymm31, 3
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14144], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+13888], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13888], 228
vpsubq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+14176], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2336], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 2
vpsllq ymm31, ymm31, 3
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14176], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+13920], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13920], 228
vpsubq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+14208], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2368], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 2
vpsllq ymm31, ymm31, 3
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14208], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+13952], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13952], 228
vpsubq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+14240], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2400], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 2
vpsllq ymm31, ymm31, 3
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14240], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+13984], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+13984], 228
vpsubq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+14272], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2432], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 2
vpsllq ymm31, ymm31, 3
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14272], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14016], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14016], 228
vpsubq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+14304], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+2464], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 2
vpsllq ymm31, ymm31, 3
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14304], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14048], 164
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14048], 228
vpsubq ymm7, ymm7, ymm30
mov eax, 14
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+14080], 84
vpsllq ymm8, ymm8, 1
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13824], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30, YMMWORD PTR [rdi+13824], 169
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+79360]
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+14112], 84
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13856], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30, YMMWORD PTR [rdi+13856], 169
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+79392]
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+14144], 84
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13888], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30, YMMWORD PTR [rdi+13888], 169
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+79424]
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+14176], 84
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13920], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30, YMMWORD PTR [rdi+13920], 169
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+79456]
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+14208], 84
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13952], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30, YMMWORD PTR [rdi+13952], 169
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+79488]
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+14240], 84
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13984], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30, YMMWORD PTR [rdi+13984], 169
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+79520]
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+14272], 84
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+14016], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30, YMMWORD PTR [rdi+14016], 169
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+79552]
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+14304], 84
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+14048], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30, YMMWORD PTR [rdi+14048], 169
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+79584]
call 53f
vmovdqu64 YMMWORD PTR [rdi+14336], ymm0
vmovdqu64 YMMWORD PTR [rdi+14368], ymm1
vmovdqu64 YMMWORD PTR [rdi+14400], ymm2
vmovdqu64 YMMWORD PTR [rdi+14432], ymm3
vmovdqu64 YMMWORD PTR [rdi+14464], ymm4
vmovdqu64 YMMWORD PTR [rdi+14496], ymm5
vmovdqu64 YMMWORD PTR [rdi+14528], ymm6
vmovdqu64 YMMWORD PTR [rdi+14560], ymm7
vmovdqu64 ymm29, YMMWORD PTR [rdi+14336]
vmovdqu64 YMMWORD PTR [rdi+13312], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14368]
vmovdqu64 YMMWORD PTR [rdi+13344], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14400]
vmovdqu64 YMMWORD PTR [rdi+13376], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14432]
vmovdqu64 YMMWORD PTR [rdi+13408], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14464]
vmovdqu64 YMMWORD PTR [rdi+13440], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14496]
vmovdqu64 YMMWORD PTR [rdi+13472], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14528]
vmovdqu64 YMMWORD PTR [rdi+13504], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14560]
vmovdqu64 YMMWORD PTR [rdi+13536], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13312]
vmovdqu64 YMMWORD PTR [rdi+14592], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13344]
vmovdqu64 YMMWORD PTR [rdi+14624], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13376]
vmovdqu64 YMMWORD PTR [rdi+14656], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13408]
vmovdqu64 YMMWORD PTR [rdi+14688], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13440]
vmovdqu64 YMMWORD PTR [rdi+14720], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13472]
vmovdqu64 YMMWORD PTR [rdi+14752], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13504]
vmovdqu64 YMMWORD PTR [rdi+14784], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13536]
vmovdqu64 YMMWORD PTR [rdi+14816], ymm29
call 61f
vmovdqu64 ymm29, YMMWORD PTR [rdi+13312]
vmovdqu64 YMMWORD PTR [rdi+16128], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13344]
vmovdqu64 YMMWORD PTR [rdi+16160], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13376]
vmovdqu64 YMMWORD PTR [rdi+16192], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13408]
vmovdqu64 YMMWORD PTR [rdi+16224], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13440]
vmovdqu64 YMMWORD PTR [rdi+16256], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13472]
vmovdqu64 YMMWORD PTR [rdi+16288], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13504]
vmovdqu64 YMMWORD PTR [rdi+16320], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13536]
vmovdqu64 YMMWORD PTR [rdi+16352], ymm29
mov ebx, 63
62:
call 61f
sub ebx, 1
jne 62b
vmovdqu64 ymm29, YMMWORD PTR [rdi+13312]
vmovdqu64 YMMWORD PTR [rdi+14848], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13344]
vmovdqu64 YMMWORD PTR [rdi+14880], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13376]
vmovdqu64 YMMWORD PTR [rdi+14912], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13408]
vmovdqu64 YMMWORD PTR [rdi+14944], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13440]
vmovdqu64 YMMWORD PTR [rdi+14976], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13472]
vmovdqu64 YMMWORD PTR [rdi+15008], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13504]
vmovdqu64 YMMWORD PTR [rdi+15040], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13536]
vmovdqu64 YMMWORD PTR [rdi+15072], ymm29
mov ebx, 64
63:
call 61f
sub ebx, 1
jne 63b
vmovdqu64 ymm29, YMMWORD PTR [rdi+13312]
vmovdqu64 YMMWORD PTR [rdi+15104], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13344]
vmovdqu64 YMMWORD PTR [rdi+15136], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13376]
vmovdqu64 YMMWORD PTR [rdi+15168], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13408]
vmovdqu64 YMMWORD PTR [rdi+15200], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13440]
vmovdqu64 YMMWORD PTR [rdi+15232], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13472]
vmovdqu64 YMMWORD PTR [rdi+15264], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13504]
vmovdqu64 YMMWORD PTR [rdi+15296], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13536]
vmovdqu64 YMMWORD PTR [rdi+15328], ymm29
mov ebx, 64
64:
call 61f
sub ebx, 1
jne 64b
vmovdqu64 ymm29, YMMWORD PTR [rdi+13312]
vmovdqu64 YMMWORD PTR [rdi+15360], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13344]
vmovdqu64 YMMWORD PTR [rdi+15392], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13376]
vmovdqu64 YMMWORD PTR [rdi+15424], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13408]
vmovdqu64 YMMWORD PTR [rdi+15456], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13440]
vmovdqu64 YMMWORD PTR [rdi+15488], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13472]
vmovdqu64 YMMWORD PTR [rdi+15520], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13504]
vmovdqu64 YMMWORD PTR [rdi+15552], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13536]
vmovdqu64 YMMWORD PTR [rdi+15584], ymm29
mov ebx, 64
65:
call 61f
sub ebx, 1
jne 65b
vmovdqu64 ymm29, YMMWORD PTR [rdi+13312]
vmovdqu64 YMMWORD PTR [rdi+15616], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13344]
vmovdqu64 YMMWORD PTR [rdi+15648], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13376]
vmovdqu64 YMMWORD PTR [rdi+15680], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13408]
vmovdqu64 YMMWORD PTR [rdi+15712], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13440]
vmovdqu64 YMMWORD PTR [rdi+15744], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13472]
vmovdqu64 YMMWORD PTR [rdi+15776], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13504]
vmovdqu64 YMMWORD PTR [rdi+15808], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13536]
vmovdqu64 YMMWORD PTR [rdi+15840], ymm29
mov ebx, 64
66:
call 61f
sub ebx, 1
jne 66b
vmovdqu64 ymm29, YMMWORD PTR [rdi+13312]
vmovdqu64 YMMWORD PTR [rdi+15872], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13344]
vmovdqu64 YMMWORD PTR [rdi+15904], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13376]
vmovdqu64 YMMWORD PTR [rdi+15936], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13408]
vmovdqu64 YMMWORD PTR [rdi+15968], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13440]
vmovdqu64 YMMWORD PTR [rdi+16000], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13472]
vmovdqu64 YMMWORD PTR [rdi+16032], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13504]
vmovdqu64 YMMWORD PTR [rdi+16064], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13536]
vmovdqu64 YMMWORD PTR [rdi+16096], ymm29
jmp 67f
61:
vpermq ymm0, YMMWORD PTR [rdi+13312], 248
mov eax, 12
kmovw k1, eax
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13312], 4
vpsubq ymm0, ymm0, ymm30
mov eax, 8
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13312], 164
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+79616]
vpermq ymm1, YMMWORD PTR [rdi+13344], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13344], 4
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13344], 164
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+79648]
vpermq ymm2, YMMWORD PTR [rdi+13376], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13376], 4
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13376], 164
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+79680]
vpermq ymm3, YMMWORD PTR [rdi+13408], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13408], 4
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13408], 164
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+79712]
vpermq ymm4, YMMWORD PTR [rdi+13440], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13440], 4
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13440], 164
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+79744]
vpermq ymm5, YMMWORD PTR [rdi+13472], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13472], 4
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13472], 164
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+79776]
vpermq ymm6, YMMWORD PTR [rdi+13504], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13504], 4
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13504], 164
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+79808]
vpermq ymm7, YMMWORD PTR [rdi+13536], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13536], 4
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13536], 164
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+79840]
vpermq ymm8, ymm0, 231
vpermq ymm9, ymm1, 231
vpermq ymm10, ymm2, 231
vpermq ymm11, ymm3, 231
vpermq ymm12, ymm4, 231
vpermq ymm13, ymm5, 231
vpermq ymm14, ymm6, 231
vpermq ymm15, ymm7, 231
call 54f
vmovdqu64 YMMWORD PTR [rdi+16384], ymm0
vmovdqu64 YMMWORD PTR [rdi+16416], ymm1
vmovdqu64 YMMWORD PTR [rdi+16448], ymm2
vmovdqu64 YMMWORD PTR [rdi+16480], ymm3
vmovdqu64 YMMWORD PTR [rdi+16512], ymm4
vmovdqu64 YMMWORD PTR [rdi+16544], ymm5
vmovdqu64 YMMWORD PTR [rdi+16576], ymm6
vmovdqu64 YMMWORD PTR [rdi+16608], ymm7
mov eax, 13
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+16384], 71
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13312], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16384], 228
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+79872]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+16416], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13344], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16416], 228
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+79904]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+16448], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13376], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16448], 228
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+79936]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+16480], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13408], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16480], 228
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+79968]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+16512], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13440], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16512], 228
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+80000]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+16544], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13472], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16544], 228
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+80032]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+16576], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13504], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16576], 228
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+80064]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+16608], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13536], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16608], 228
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+80096]
vpermq ymm8, YMMWORD PTR [rdi+16384], 0
mov eax, 14
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16384], 168
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+80128]
vpermq ymm9, YMMWORD PTR [rdi+16416], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16416], 168
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+80160]
vpermq ymm10, YMMWORD PTR [rdi+16448], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16448], 168
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+80192]
vpermq ymm11, YMMWORD PTR [rdi+16480], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16480], 168
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+80224]
vpermq ymm12, YMMWORD PTR [rdi+16512], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16512], 168
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+80256]
vpermq ymm13, YMMWORD PTR [rdi+16544], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16544], 168
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+80288]
vpermq ymm14, YMMWORD PTR [rdi+16576], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16576], 168
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+80320]
vpermq ymm15, YMMWORD PTR [rdi+16608], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16608], 168
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+80352]
call 54f
vmovdqu64 YMMWORD PTR [rdi+13312], ymm0
vmovdqu64 YMMWORD PTR [rdi+13344], ymm1
vmovdqu64 YMMWORD PTR [rdi+13376], ymm2
vmovdqu64 YMMWORD PTR [rdi+13408], ymm3
vmovdqu64 YMMWORD PTR [rdi+13440], ymm4
vmovdqu64 YMMWORD PTR [rdi+13472], ymm5
vmovdqu64 YMMWORD PTR [rdi+13504], ymm6
vmovdqu64 YMMWORD PTR [rdi+13536], ymm7
ret
67:
mov eax, 7
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+14592], 198
mov eax, 8
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14848], 164
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+14624], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14880], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+14656], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14912], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+14688], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14944], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+14720], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14976], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+14752], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15008], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+14784], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15040], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+14816], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15072], 164
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+14592], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14848], 36
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+14624], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14880], 36
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+14656], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14912], 36
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+14688], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14944], 36
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+14720], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14976], 36
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+14752], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15008], 36
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+14784], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15040], 36
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+14816], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15072], 36
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+16384], ymm0
vmovdqu64 YMMWORD PTR [rdi+16416], ymm1
vmovdqu64 YMMWORD PTR [rdi+16448], ymm2
vmovdqu64 YMMWORD PTR [rdi+16480], ymm3
vmovdqu64 YMMWORD PTR [rdi+16512], ymm4
vmovdqu64 YMMWORD PTR [rdi+16544], ymm5
vmovdqu64 YMMWORD PTR [rdi+16576], ymm6
vmovdqu64 YMMWORD PTR [rdi+16608], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+14848], 225
mov eax, 12
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15104], 100
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+14880], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15136], 100
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+14912], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15168], 100
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+14944], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15200], 100
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+14976], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15232], 100
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+15008], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15264], 100
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+15040], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15296], 100
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+15072], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15328], 100
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+14848], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15104], 68
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+14880], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15136], 68
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+14912], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15168], 68
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+14944], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15200], 68
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+14976], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15232], 68
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+15008], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15264], 68
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+15040], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15296], 68
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+15072], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15328], 68
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+16640], ymm0
vmovdqu64 YMMWORD PTR [rdi+16672], ymm1
vmovdqu64 YMMWORD PTR [rdi+16704], ymm2
vmovdqu64 YMMWORD PTR [rdi+16736], ymm3
vmovdqu64 YMMWORD PTR [rdi+16768], ymm4
vmovdqu64 YMMWORD PTR [rdi+16800], ymm5
vmovdqu64 YMMWORD PTR [rdi+16832], ymm6
vmovdqu64 YMMWORD PTR [rdi+16864], ymm7
mov eax, 14
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+15360], 24
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15104], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+15392], 24
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15136], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+15424], 24
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15168], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+15456], 24
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15200], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+15488], 24
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15232], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+15520], 24
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15264], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+15552], 24
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15296], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+15584], 24
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15328], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+15360], 80
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15104], 229
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+15392], 80
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15136], 229
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+15424], 80
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15168], 229
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+15456], 80
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15200], 229
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+15488], 80
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15232], 229
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+15520], 80
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15264], 229
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+15552], 80
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15296], 229
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+15584], 80
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15328], 229
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+16896], ymm0
vmovdqu64 YMMWORD PTR [rdi+16928], ymm1
vmovdqu64 YMMWORD PTR [rdi+16960], ymm2
vmovdqu64 YMMWORD PTR [rdi+16992], ymm3
vmovdqu64 YMMWORD PTR [rdi+17024], ymm4
vmovdqu64 YMMWORD PTR [rdi+17056], ymm5
vmovdqu64 YMMWORD PTR [rdi+17088], ymm6
vmovdqu64 YMMWORD PTR [rdi+17120], ymm7
mov eax, 7
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+15616], 198
mov eax, 8
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15872], 164
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+15648], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15904], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+15680], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15936], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+15712], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15968], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+15744], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16000], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+15776], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16032], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+15808], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16064], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+15840], 198
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16096], 164
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+15616], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15872], 36
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+15648], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15904], 36
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+15680], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15936], 36
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+15712], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15968], 36
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+15744], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16000], 36
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+15776], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16032], 36
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+15808], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16064], 36
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+15840], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16096], 36
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+17152], ymm0
vmovdqu64 YMMWORD PTR [rdi+17184], ymm1
vmovdqu64 YMMWORD PTR [rdi+17216], ymm2
vmovdqu64 YMMWORD PTR [rdi+17248], ymm3
vmovdqu64 YMMWORD PTR [rdi+17280], ymm4
vmovdqu64 YMMWORD PTR [rdi+17312], ymm5
vmovdqu64 YMMWORD PTR [rdi+17344], ymm6
vmovdqu64 YMMWORD PTR [rdi+17376], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+15872], 225
mov eax, 12
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16128], 100
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+15904], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16160], 100
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+15936], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16192], 100
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+15968], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16224], 100
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+16000], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16256], 100
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+16032], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16288], 100
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+16064], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16320], 100
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+16096], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16352], 100
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+15872], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16128], 68
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+15904], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16160], 68
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+15936], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16192], 68
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+15968], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16224], 68
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+16000], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16256], 68
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+16032], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16288], 68
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+16064], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16320], 68
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+16096], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16352], 68
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+17408], ymm0
vmovdqu64 YMMWORD PTR [rdi+17440], ymm1
vmovdqu64 YMMWORD PTR [rdi+17472], ymm2
vmovdqu64 YMMWORD PTR [rdi+17504], ymm3
vmovdqu64 YMMWORD PTR [rdi+17536], ymm4
vmovdqu64 YMMWORD PTR [rdi+17568], ymm5
vmovdqu64 YMMWORD PTR [rdi+17600], ymm6
vmovdqu64 YMMWORD PTR [rdi+17632], ymm7
mov eax, 6
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+14592], 252
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16128], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14592], 232
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16384], 100
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+14624], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16160], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14624], 232
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16416], 100
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+14656], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16192], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14656], 232
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16448], 100
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+14688], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16224], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14688], 232
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16480], 100
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+14720], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16256], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14720], 232
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16512], 100
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+14752], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16288], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14752], 232
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16544], 100
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+14784], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16320], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14784], 232
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16576], 100
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+14816], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16352], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14816], 232
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16608], 100
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+16128], 229
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14592], 236
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14592], 232
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16384], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16384], 164
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+16160], 229
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14624], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14624], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16416], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16416], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+16192], 229
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14656], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14656], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16448], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16448], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+16224], 229
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14688], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14688], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16480], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16480], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+16256], 229
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14720], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14720], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16512], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16512], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+16288], 229
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14752], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14752], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16544], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16544], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+16320], 229
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14784], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14784], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16576], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16576], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+16352], 229
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14816], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+14816], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16608], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16608], 164
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+17664], ymm0
vmovdqu64 YMMWORD PTR [rdi+17696], ymm1
vmovdqu64 YMMWORD PTR [rdi+17728], ymm2
vmovdqu64 YMMWORD PTR [rdi+17760], ymm3
vmovdqu64 YMMWORD PTR [rdi+17792], ymm4
vmovdqu64 YMMWORD PTR [rdi+17824], ymm5
vmovdqu64 YMMWORD PTR [rdi+17856], ymm6
vmovdqu64 YMMWORD PTR [rdi+17888], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+14848], 239
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14848], 230
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16640], 196
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15104], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15104], 164
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+14880], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14880], 230
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16672], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15136], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15136], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+14912], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14912], 230
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16704], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15168], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15168], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+14944], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14944], 230
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16736], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15200], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15200], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+14976], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14976], 230
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16768], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15232], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15232], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+15008], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15008], 230
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16800], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15264], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15264], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+15040], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15040], 230
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16832], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15296], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15296], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+15072], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15072], 230
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16864], 196
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15328], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15328], 164
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+14848], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14848], 230
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16384], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16640], 212
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15104], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15104], 164
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+14880], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14880], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16416], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16672], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15136], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15136], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+14912], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14912], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16448], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16704], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15168], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15168], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+14944], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14944], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16480], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16736], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15200], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15200], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+14976], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14976], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16512], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16768], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15232], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15232], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+15008], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15008], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16544], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16800], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15264], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15264], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+15040], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15040], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16576], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16832], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15296], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15296], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+15072], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15072], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16608], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16864], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15328], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15328], 164
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+17920], ymm0
vmovdqu64 YMMWORD PTR [rdi+17952], ymm1
vmovdqu64 YMMWORD PTR [rdi+17984], ymm2
vmovdqu64 YMMWORD PTR [rdi+18016], ymm3
vmovdqu64 YMMWORD PTR [rdi+18048], ymm4
vmovdqu64 YMMWORD PTR [rdi+18080], ymm5
vmovdqu64 YMMWORD PTR [rdi+18112], ymm6
vmovdqu64 YMMWORD PTR [rdi+18144], ymm7
mov eax, 12
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+15360], 244
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15104], 231
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16640], 236
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15360], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+15392], 244
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15136], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16672], 236
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15392], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+15424], 244
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15168], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16704], 236
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15424], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+15456], 244
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15200], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16736], 236
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15456], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+15488], 244
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15232], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16768], 236
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15488], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+15520], 244
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15264], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16800], 236
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15520], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+15552], 244
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15296], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16832], 236
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15552], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+15584], 244
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15328], 231
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16864], 236
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15584], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+16640], 230
vpsllq ymm8, ymm8, 2
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16896], 224
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15360], 244
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15360], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16896], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+16672], 230
vpsllq ymm9, ymm9, 2
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16928], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15392], 244
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15392], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16928], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+16704], 230
vpsllq ymm10, ymm10, 2
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16960], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15424], 244
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15424], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16960], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+16736], 230
vpsllq ymm11, ymm11, 2
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16992], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15456], 244
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15456], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+16992], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+16768], 230
vpsllq ymm12, ymm12, 2
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17024], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15488], 244
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15488], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17024], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+16800], 230
vpsllq ymm13, ymm13, 2
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17056], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15520], 244
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15520], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17056], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+16832], 230
vpsllq ymm14, ymm14, 2
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17088], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15552], 244
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15552], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17088], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+16864], 230
vpsllq ymm15, ymm15, 2
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17120], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15584], 244
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15584], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17120], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+18176], ymm0
vmovdqu64 YMMWORD PTR [rdi+18208], ymm1
vmovdqu64 YMMWORD PTR [rdi+18240], ymm2
vmovdqu64 YMMWORD PTR [rdi+18272], ymm3
vmovdqu64 YMMWORD PTR [rdi+18304], ymm4
vmovdqu64 YMMWORD PTR [rdi+18336], ymm5
vmovdqu64 YMMWORD PTR [rdi+18368], ymm6
vmovdqu64 YMMWORD PTR [rdi+18400], ymm7
mov eax, 6
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+15616], 252
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16896], 230
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15616], 232
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17152], 100
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+15648], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16928], 230
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15648], 232
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17184], 100
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+15680], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16960], 230
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15680], 232
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17216], 100
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+15712], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16992], 230
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15712], 232
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17248], 100
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+15744], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17024], 230
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15744], 232
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17280], 100
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+15776], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17056], 230
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15776], 232
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17312], 100
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+15808], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17088], 230
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15808], 232
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17344], 100
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+15840], 252
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17120], 230
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15840], 232
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17376], 100
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+16896], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15616], 236
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15616], 232
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17152], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17152], 164
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+16928], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15648], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15648], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17184], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17184], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+16960], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15680], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15680], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17216], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17216], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+16992], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15712], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15712], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17248], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17248], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+17024], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15744], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15744], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17280], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17280], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+17056], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15776], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15776], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17312], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17312], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+17088], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15808], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15808], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17344], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17344], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+17120], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15840], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15840], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17376], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17376], 164
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+18432], ymm0
vmovdqu64 YMMWORD PTR [rdi+18464], ymm1
vmovdqu64 YMMWORD PTR [rdi+18496], ymm2
vmovdqu64 YMMWORD PTR [rdi+18528], ymm3
vmovdqu64 YMMWORD PTR [rdi+18560], ymm4
vmovdqu64 YMMWORD PTR [rdi+18592], ymm5
vmovdqu64 YMMWORD PTR [rdi+18624], ymm6
vmovdqu64 YMMWORD PTR [rdi+18656], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+15872], 239
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15872], 230
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17408], 196
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16128], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16128], 164
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+15904], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15904], 230
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17440], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16160], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16160], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+15936], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15936], 230
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17472], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16192], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16192], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+15968], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15968], 230
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17504], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16224], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16224], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+16000], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16000], 230
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17536], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16256], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16256], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+16032], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16032], 230
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17568], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16288], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16288], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+16064], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16064], 230
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17600], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16320], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16320], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+16096], 239
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16096], 230
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17632], 196
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16352], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16352], 164
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+15872], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15872], 230
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17152], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17408], 212
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16128], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16128], 164
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+15904], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15904], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17184], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17440], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16160], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16160], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+15936], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15936], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17216], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17472], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16192], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16192], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+15968], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15968], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17248], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17504], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16224], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16224], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+16000], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16000], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17280], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17536], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16256], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16256], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+16032], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16032], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17312], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17568], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16288], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16288], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+16064], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16064], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17344], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17600], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16320], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16320], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+16096], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16096], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+17376], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17632], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16352], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16352], 164
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+18688], ymm0
vmovdqu64 YMMWORD PTR [rdi+18720], ymm1
vmovdqu64 YMMWORD PTR [rdi+18752], ymm2
vmovdqu64 YMMWORD PTR [rdi+18784], ymm3
vmovdqu64 YMMWORD PTR [rdi+18816], ymm4
vmovdqu64 YMMWORD PTR [rdi+18848], ymm5
vmovdqu64 YMMWORD PTR [rdi+18880], ymm6
vmovdqu64 YMMWORD PTR [rdi+18912], ymm7
mov eax, 1
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+16128], 231
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17408], 236
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16384], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17664], 212
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14592], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14592], 164
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+16160], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17440], 236
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16416], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17696], 212
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14624], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14624], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+16192], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17472], 236
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16448], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17728], 212
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14656], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14656], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+16224], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17504], 236
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16480], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17760], 212
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14688], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14688], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+16256], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17536], 236
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16512], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17792], 212
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14720], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14720], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+16288], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17568], 236
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16544], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17824], 212
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14752], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14752], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+16320], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17600], 236
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16576], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17856], 212
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14784], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14784], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+16352], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17632], 236
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16608], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17888], 212
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14816], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14816], 164
vpaddq ymm7, ymm7, ymm30
mov eax, 14
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+17664], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+17408], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16384], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+17696], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+17440], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16416], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+17728], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+17472], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16448], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+17760], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+17504], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16480], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+17792], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+17536], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16512], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+17824], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+17568], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16544], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+17856], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+17600], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16576], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+17888], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+17632], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16608], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+18944], ymm0
vmovdqu64 YMMWORD PTR [rdi+18976], ymm1
vmovdqu64 YMMWORD PTR [rdi+19008], ymm2
vmovdqu64 YMMWORD PTR [rdi+19040], ymm3
vmovdqu64 YMMWORD PTR [rdi+19072], ymm4
vmovdqu64 YMMWORD PTR [rdi+19104], ymm5
vmovdqu64 YMMWORD PTR [rdi+19136], ymm6
vmovdqu64 YMMWORD PTR [rdi+19168], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+17920], 160
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17664], 231
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16384], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14848], 244
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14848], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+17952], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17696], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16416], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14880], 244
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14880], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+17984], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17728], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16448], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14912], 244
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14912], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+18016], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17760], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16480], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14944], 244
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14944], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+18048], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17792], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16512], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14976], 244
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+14976], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+18080], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17824], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16544], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15008], 244
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15008], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+18112], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17856], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16576], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15040], 244
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15040], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+18144], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17888], 231
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16608], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15072], 244
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15072], 228
vpaddq ymm7, ymm7, ymm30
mov eax, 14
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+17920], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17664], 231
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16384], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+17952], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17696], 231
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16416], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+17984], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17728], 231
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16448], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+18016], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17760], 231
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16480], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+18048], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17792], 231
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16512], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+18080], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17824], 231
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16544], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+18112], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17856], 231
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16576], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+18144], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17888], 231
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16608], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+19200], ymm0
vmovdqu64 YMMWORD PTR [rdi+19232], ymm1
vmovdqu64 YMMWORD PTR [rdi+19264], ymm2
vmovdqu64 YMMWORD PTR [rdi+19296], ymm3
vmovdqu64 YMMWORD PTR [rdi+19328], ymm4
vmovdqu64 YMMWORD PTR [rdi+19360], ymm5
vmovdqu64 YMMWORD PTR [rdi+19392], ymm6
vmovdqu64 YMMWORD PTR [rdi+19424], ymm7
mov eax, 12
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+18176], 148
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16640], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17920], 231
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15104], 236
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15104], 232
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16896], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+18208], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16672], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17952], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15136], 236
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15136], 232
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16928], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+18240], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16704], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17984], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15168], 236
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15168], 232
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16960], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+18272], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16736], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18016], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15200], 236
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15200], 232
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16992], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+18304], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16768], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18048], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15232], 236
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15232], 232
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17024], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+18336], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16800], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18080], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15264], 236
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15264], 232
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17056], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+18368], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16832], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18112], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15296], 236
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15296], 232
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17088], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+18400], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16864], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18144], 231
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15328], 236
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15328], 232
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17120], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm7, ymm7, ymm30
mov eax, 14
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+18176], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16640], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17920], 231
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16896], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+18208], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16672], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17952], 231
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16928], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+18240], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16704], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17984], 231
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16960], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+18272], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16736], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18016], 231
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16992], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+18304], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16768], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18048], 231
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17024], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+18336], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16800], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18080], 231
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17056], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+18368], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16832], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18112], 231
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17088], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+18400], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16864], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18144], 231
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17120], 100
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+19456], ymm0
vmovdqu64 YMMWORD PTR [rdi+19488], ymm1
vmovdqu64 YMMWORD PTR [rdi+19520], ymm2
vmovdqu64 YMMWORD PTR [rdi+19552], ymm3
vmovdqu64 YMMWORD PTR [rdi+19584], ymm4
vmovdqu64 YMMWORD PTR [rdi+19616], ymm5
vmovdqu64 YMMWORD PTR [rdi+19648], ymm6
vmovdqu64 YMMWORD PTR [rdi+19680], ymm7
mov eax, 6
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+18432], 208
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15360], 231
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15360], 230
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17152], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15616], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15616], 164
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+18464], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15392], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15392], 230
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17184], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15648], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15648], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+18496], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15424], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15424], 230
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17216], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15680], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15680], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+18528], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15456], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15456], 230
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17248], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15712], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15712], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+18560], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15488], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15488], 230
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17280], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15744], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15744], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+18592], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15520], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15520], 230
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17312], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15776], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15776], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+18624], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15552], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15552], 230
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17344], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15808], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15808], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+18656], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15584], 231
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15584], 230
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17376], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15840], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15840], 164
vpaddq ymm7, ymm7, ymm30
mov eax, 14
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+18432], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18176], 231
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17152], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+18464], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18208], 231
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17184], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+18496], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18240], 231
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17216], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+18528], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18272], 231
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17248], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+18560], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18304], 231
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17280], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+18592], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18336], 231
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17312], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+18624], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18368], 231
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17344], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+18656], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18400], 231
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17376], 196
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+19712], ymm0
vmovdqu64 YMMWORD PTR [rdi+19744], ymm1
vmovdqu64 YMMWORD PTR [rdi+19776], ymm2
vmovdqu64 YMMWORD PTR [rdi+19808], ymm3
vmovdqu64 YMMWORD PTR [rdi+19840], ymm4
vmovdqu64 YMMWORD PTR [rdi+19872], ymm5
vmovdqu64 YMMWORD PTR [rdi+19904], ymm6
vmovdqu64 YMMWORD PTR [rdi+19936], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+18688], 160
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18432], 231
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17152], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15872], 244
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15872], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+18720], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18464], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17184], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15904], 244
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15904], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+18752], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18496], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17216], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15936], 244
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15936], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+18784], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18528], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17248], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15968], 244
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+15968], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+18816], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18560], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17280], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16000], 244
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16000], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+18848], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18592], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17312], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16032], 244
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16032], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+18880], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18624], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17344], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16064], 244
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16064], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+18912], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18656], 231
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17376], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16096], 244
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16096], 228
vpaddq ymm7, ymm7, ymm30
mov eax, 14
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+18688], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18432], 231
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17152], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+18720], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18464], 231
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17184], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+18752], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18496], 231
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17216], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+18784], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18528], 231
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17248], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+18816], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18560], 231
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17280], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+18848], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18592], 231
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17312], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+18880], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18624], 231
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17344], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+18912], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18656], 231
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17376], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+19968], ymm0
vmovdqu64 YMMWORD PTR [rdi+20000], ymm1
vmovdqu64 YMMWORD PTR [rdi+20032], ymm2
vmovdqu64 YMMWORD PTR [rdi+20064], ymm3
vmovdqu64 YMMWORD PTR [rdi+20096], ymm4
vmovdqu64 YMMWORD PTR [rdi+20128], ymm5
vmovdqu64 YMMWORD PTR [rdi+20160], ymm6
vmovdqu64 YMMWORD PTR [rdi+20192], ymm7
mov eax, 12
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+18944], 148
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17408], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18688], 231
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16128], 236
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16128], 232
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18944], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+18976], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17440], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18720], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16160], 236
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16160], 232
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18976], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+19008], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17472], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18752], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16192], 236
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16192], 232
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19008], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+19040], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17504], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18784], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16224], 236
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16224], 232
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19040], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+19072], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17536], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18816], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16256], 236
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16256], 232
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19072], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+19104], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17568], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18848], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16288], 236
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16288], 232
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19104], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+19136], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17600], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18880], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16320], 236
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16320], 232
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19136], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+19168], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17632], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18912], 231
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16352], 236
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16352], 232
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19168], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm7, ymm7, ymm30
mov eax, 6
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+18944], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17408], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18688], 231
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16384], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17664], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+18976], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17440], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18720], 231
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16416], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17696], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+19008], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17472], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18752], 231
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16448], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17728], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+19040], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17504], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18784], 231
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16480], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17760], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+19072], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17536], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18816], 231
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16512], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17792], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+19104], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17568], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18848], 231
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16544], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17824], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+19136], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17600], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18880], 231
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16576], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17856], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+19168], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17632], 230
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18912], 231
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16608], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17888], 100
vpaddq ymm15, ymm15, ymm30
call 53f
vmovdqu64 YMMWORD PTR [rdi+20224], ymm0
vmovdqu64 YMMWORD PTR [rdi+20256], ymm1
vmovdqu64 YMMWORD PTR [rdi+20288], ymm2
vmovdqu64 YMMWORD PTR [rdi+20320], ymm3
vmovdqu64 YMMWORD PTR [rdi+20352], ymm4
vmovdqu64 YMMWORD PTR [rdi+20384], ymm5
vmovdqu64 YMMWORD PTR [rdi+20416], ymm6
vmovdqu64 YMMWORD PTR [rdi+20448], ymm7
mov eax, 1
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+17664], 230
vpsllq ymm0, ymm0, 1
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19200], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17920], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19456], 36
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19200], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19456], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+17696], 230
vpsllq ymm1, ymm1, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19232], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17952], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19488], 36
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19232], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19488], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+17728], 230
vpsllq ymm2, ymm2, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19264], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17984], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19520], 36
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19264], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19520], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+17760], 230
vpsllq ymm3, ymm3, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19296], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18016], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19552], 36
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19296], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19552], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+17792], 230
vpsllq ymm4, ymm4, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19328], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18048], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19584], 36
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19328], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19584], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+17824], 230
vpsllq ymm5, ymm5, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19360], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18080], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19616], 36
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19360], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19616], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+17856], 230
vpsllq ymm6, ymm6, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19392], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18112], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19648], 36
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19392], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19648], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+17888], 230
vpsllq ymm7, ymm7, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19424], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18144], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19680], 36
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19424], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19680], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm7, ymm7, ymm30
mov eax, 5
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+19200], 244
mov eax, 10
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+17920], 224
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16384], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16640], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+19232], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+17952], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16416], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16672], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+19264], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+17984], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16448], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16704], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+19296], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18016], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16480], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16736], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+19328], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18048], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16512], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16768], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+19360], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18080], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16544], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16800], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+19392], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18112], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16576], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16832], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+19424], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18144], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16608], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16864], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
call 53f
vmovdqu64 YMMWORD PTR [rdi+20480], ymm0
vmovdqu64 YMMWORD PTR [rdi+20512], ymm1
vmovdqu64 YMMWORD PTR [rdi+20544], ymm2
vmovdqu64 YMMWORD PTR [rdi+20576], ymm3
vmovdqu64 YMMWORD PTR [rdi+20608], ymm4
vmovdqu64 YMMWORD PTR [rdi+20640], ymm5
vmovdqu64 YMMWORD PTR [rdi+20672], ymm6
vmovdqu64 YMMWORD PTR [rdi+20704], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+18176], 244
vpsllq ymm0, ymm0, 1
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19456], 236
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19712], 164
vpaddq ymm0, ymm0, ymm30
mov eax, 10
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19712], 224
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+18208], 244
vpsllq ymm1, ymm1, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19488], 236
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19744], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19744], 224
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+18240], 244
vpsllq ymm2, ymm2, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19520], 236
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19776], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19776], 224
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+18272], 244
vpsllq ymm3, ymm3, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19552], 236
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19808], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19808], 224
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+18304], 244
vpsllq ymm4, ymm4, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19584], 236
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19840], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19840], 224
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+18336], 244
vpsllq ymm5, ymm5, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19616], 236
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19872], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19872], 224
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+18368], 244
vpsllq ymm6, ymm6, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19648], 236
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19904], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19904], 224
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+18400], 244
vpsllq ymm7, ymm7, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19680], 236
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19936], 164
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19936], 224
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm7, ymm7, ymm30
mov eax, 1
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+19456], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16896], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18176], 232
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+19712], 212
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17152], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18432], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+19488], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16928], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18208], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+19744], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17184], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18464], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+19520], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16960], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18240], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+19776], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17216], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18496], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+19552], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+16992], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18272], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+19808], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17248], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18528], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+19584], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17024], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18304], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+19840], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17280], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18560], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+19616], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17056], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18336], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+19872], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17312], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18592], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+19648], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17088], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18368], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+19904], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17344], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18624], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+19680], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17120], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18400], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+19936], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+17376], 36
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18656], 100
vpaddq ymm15, ymm15, ymm30
call 53f
vmovdqu64 YMMWORD PTR [rdi+20736], ymm0
vmovdqu64 YMMWORD PTR [rdi+20768], ymm1
vmovdqu64 YMMWORD PTR [rdi+20800], ymm2
vmovdqu64 YMMWORD PTR [rdi+20832], ymm3
vmovdqu64 YMMWORD PTR [rdi+20864], ymm4
vmovdqu64 YMMWORD PTR [rdi+20896], ymm5
vmovdqu64 YMMWORD PTR [rdi+20928], ymm6
vmovdqu64 YMMWORD PTR [rdi+20960], ymm7
mov eax, 1
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+18432], 230
vpsllq ymm0, ymm0, 1
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19968], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18688], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20224], 36
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+19968], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20224], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+18464], 230
vpsllq ymm1, ymm1, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20000], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18720], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20256], 36
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20000], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20256], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+18496], 230
vpsllq ymm2, ymm2, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20032], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18752], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20288], 36
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20032], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20288], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+18528], 230
vpsllq ymm3, ymm3, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20064], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18784], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20320], 36
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20064], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20320], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+18560], 230
vpsllq ymm4, ymm4, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20096], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18816], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20352], 36
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20096], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20352], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+18592], 230
vpsllq ymm5, ymm5, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20128], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18848], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20384], 36
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20128], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20384], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+18624], 230
vpsllq ymm6, ymm6, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20160], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18880], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20416], 36
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20160], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20416], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+18656], 230
vpsllq ymm7, ymm7, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20192], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18912], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20448], 36
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20192], 232
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+20448], 100
vmovdqa64 ymm31, ymm30
vpsllq ymm30, ymm30, 1
vpsllq ymm31, ymm31, 2
vpaddq ymm30, ymm30, ymm31
vpsubq ymm7, ymm7, ymm30
mov eax, 5
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+19968], 244
mov eax, 10
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18688], 224
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17152], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17408], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+20000], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18720], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17184], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17440], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+20032], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18752], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17216], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17472], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+20064], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18784], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17248], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17504], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+20096], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18816], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17280], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17536], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+20128], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18848], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17312], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17568], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+20160], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18880], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17344], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17600], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+20192], 244
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+18912], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17376], 236
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+17632], 164
vpsllq ymm30, ymm30, 2
vpaddq ymm15, ymm15, ymm30
call 53f
vmovdqu64 YMMWORD PTR [rdi+20992], ymm0
vmovdqu64 YMMWORD PTR [rdi+21024], ymm1
vmovdqu64 YMMWORD PTR [rdi+21056], ymm2
vmovdqu64 YMMWORD PTR [rdi+21088], ymm3
vmovdqu64 YMMWORD PTR [rdi+21120], ymm4
vmovdqu64 YMMWORD PTR [rdi+21152], ymm5
vmovdqu64 YMMWORD PTR [rdi+21184], ymm6
vmovdqu64 YMMWORD PTR [rdi+21216], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+18944]
vpsllq ymm0, ymm0, 1
vmovdqu64 ymm1, YMMWORD PTR [rdi+18976]
vpsllq ymm1, ymm1, 1
vmovdqu64 ymm2, YMMWORD PTR [rdi+19008]
vpsllq ymm2, ymm2, 1
vmovdqu64 ymm3, YMMWORD PTR [rdi+19040]
vpsllq ymm3, ymm3, 1
vmovdqu64 ymm4, YMMWORD PTR [rdi+19072]
vpsllq ymm4, ymm4, 1
vmovdqu64 ymm5, YMMWORD PTR [rdi+19104]
vpsllq ymm5, ymm5, 1
vmovdqu64 ymm6, YMMWORD PTR [rdi+19136]
vpsllq ymm6, ymm6, 1
vmovdqu64 ymm7, YMMWORD PTR [rdi+19168]
vpsllq ymm7, ymm7, 1
vpermq ymm8, YMMWORD PTR [rdi+20224], 230
vpermq ymm9, YMMWORD PTR [rdi+20256], 230
vpermq ymm10, YMMWORD PTR [rdi+20288], 230
vpermq ymm11, YMMWORD PTR [rdi+20320], 230
vpermq ymm12, YMMWORD PTR [rdi+20352], 230
vpermq ymm13, YMMWORD PTR [rdi+20384], 230
vpermq ymm14, YMMWORD PTR [rdi+20416], 230
vpermq ymm15, YMMWORD PTR [rdi+20448], 230
call 54f
vmovdqu64 YMMWORD PTR [rdi+21248], ymm0
vmovdqu64 YMMWORD PTR [rdi+21280], ymm1
vmovdqu64 YMMWORD PTR [rdi+21312], ymm2
vmovdqu64 YMMWORD PTR [rdi+21344], ymm3
vmovdqu64 YMMWORD PTR [rdi+21376], ymm4
vmovdqu64 YMMWORD PTR [rdi+21408], ymm5
vmovdqu64 YMMWORD PTR [rdi+21440], ymm6
vmovdqu64 YMMWORD PTR [rdi+21472], ymm7
mov eax, 13
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+18944], 229
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17664], 236
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+18976], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17696], 236
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+19008], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17728], 236
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+19040], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17760], 236
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+19072], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17792], 236
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+19104], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17824], 236
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+19136], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17856], 236
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+19168], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17888], 236
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+18688], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17920], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+18720], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17952], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+18752], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17984], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+18784], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18016], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+18816], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18048], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+18848], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18080], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+18880], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18112], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+18912], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18144], 232
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+14592], ymm0
vmovdqu64 YMMWORD PTR [rdi+14624], ymm1
vmovdqu64 YMMWORD PTR [rdi+14656], ymm2
vmovdqu64 YMMWORD PTR [rdi+14688], ymm3
vmovdqu64 YMMWORD PTR [rdi+14720], ymm4
vmovdqu64 YMMWORD PTR [rdi+14752], ymm5
vmovdqu64 YMMWORD PTR [rdi+14784], ymm6
vmovdqu64 YMMWORD PTR [rdi+14816], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+14592]
vmovdqu64 ymm1, YMMWORD PTR [rdi+14624]
vmovdqu64 ymm2, YMMWORD PTR [rdi+14656]
vmovdqu64 ymm3, YMMWORD PTR [rdi+14688]
vmovdqu64 ymm4, YMMWORD PTR [rdi+14720]
vmovdqu64 ymm5, YMMWORD PTR [rdi+14752]
vmovdqu64 ymm6, YMMWORD PTR [rdi+14784]
vmovdqu64 ymm7, YMMWORD PTR [rdi+14816]
mov eax, 13
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+18432], 231
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18176], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+18464], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18208], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+18496], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18240], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+18528], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18272], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+18560], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18304], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+18592], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18336], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+18624], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18368], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+18656], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+18400], 228
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+14848], ymm0
vmovdqu64 YMMWORD PTR [rdi+14880], ymm1
vmovdqu64 YMMWORD PTR [rdi+14912], ymm2
vmovdqu64 YMMWORD PTR [rdi+14944], ymm3
vmovdqu64 YMMWORD PTR [rdi+14976], ymm4
vmovdqu64 YMMWORD PTR [rdi+15008], ymm5
vmovdqu64 YMMWORD PTR [rdi+15040], ymm6
vmovdqu64 YMMWORD PTR [rdi+15072], ymm7
vpermq ymm0, YMMWORD PTR [rdi+14848], 212
vpermq ymm1, YMMWORD PTR [rdi+14880], 212
vpermq ymm2, YMMWORD PTR [rdi+14912], 212
vpermq ymm3, YMMWORD PTR [rdi+14944], 212
vpermq ymm4, YMMWORD PTR [rdi+14976], 212
vpermq ymm5, YMMWORD PTR [rdi+15008], 212
vpermq ymm6, YMMWORD PTR [rdi+15040], 212
vpermq ymm7, YMMWORD PTR [rdi+15072], 212
mov eax, 11
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+18432], 224
mov eax, 12
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14848], 196
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+18464], 224
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14880], 196
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+18496], 224
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14912], 196
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+18528], 224
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14944], 196
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+18560], 224
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14976], 196
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+18592], 224
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15008], 196
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+18624], 224
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15040], 196
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+18656], 224
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15072], 196
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+15104], ymm0
vmovdqu64 YMMWORD PTR [rdi+15136], ymm1
vmovdqu64 YMMWORD PTR [rdi+15168], ymm2
vmovdqu64 YMMWORD PTR [rdi+15200], ymm3
vmovdqu64 YMMWORD PTR [rdi+15232], ymm4
vmovdqu64 YMMWORD PTR [rdi+15264], ymm5
vmovdqu64 YMMWORD PTR [rdi+15296], ymm6
vmovdqu64 YMMWORD PTR [rdi+15328], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+15104], 100
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14592], 212
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+15136], 100
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14624], 212
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+15168], 100
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14656], 212
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+15200], 100
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14688], 212
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+15232], 100
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14720], 212
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+15264], 100
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14752], 212
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+15296], 100
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14784], 212
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+15328], 100
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14816], 212
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+18176], 229
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18432], 236
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15104], 196
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+14592], 36
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+18208], 229
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18464], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15136], 196
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+14624], 36
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+18240], 229
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18496], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15168], 196
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+14656], 36
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+18272], 229
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18528], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15200], 196
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+14688], 36
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+18304], 229
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18560], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15232], 196
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+14720], 36
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+18336], 229
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18592], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15264], 196
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+14752], 36
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+18368], 229
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18624], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15296], 196
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+14784], 36
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+18400], 229
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18656], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15328], 196
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+14816], 36
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+15360], ymm0
vmovdqu64 YMMWORD PTR [rdi+15392], ymm1
vmovdqu64 YMMWORD PTR [rdi+15424], ymm2
vmovdqu64 YMMWORD PTR [rdi+15456], ymm3
vmovdqu64 YMMWORD PTR [rdi+15488], ymm4
vmovdqu64 YMMWORD PTR [rdi+15520], ymm5
vmovdqu64 YMMWORD PTR [rdi+15552], ymm6
vmovdqu64 YMMWORD PTR [rdi+15584], ymm7
mov eax, 13
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+15360], 84
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17664], 236
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+15392], 84
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17696], 236
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+15424], 84
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17728], 236
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+15456], 84
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17760], 236
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+15488], 84
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17792], 236
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+15520], 84
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17824], 236
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+15552], 84
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17856], 236
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+15584], 84
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+17888], 236
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+17920], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15360], 224
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18944], 212
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+18688], 164
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+17952], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15392], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+18976], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+18720], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+17984], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15424], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19008], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+18752], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+18016], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15456], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19040], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+18784], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+18048], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15488], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19072], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+18816], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+18080], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15520], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19104], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+18848], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+18112], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15552], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19136], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+18880], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+18144], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15584], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+19168], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+18912], 164
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+15616], ymm0
vmovdqu64 YMMWORD PTR [rdi+15648], ymm1
vmovdqu64 YMMWORD PTR [rdi+15680], ymm2
vmovdqu64 YMMWORD PTR [rdi+15712], ymm3
vmovdqu64 YMMWORD PTR [rdi+15744], ymm4
vmovdqu64 YMMWORD PTR [rdi+15776], ymm5
vmovdqu64 YMMWORD PTR [rdi+15808], ymm6
vmovdqu64 YMMWORD PTR [rdi+15840], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+15616], 228
vmovdqa64 ymm31, ymm0
vpsllq ymm31, ymm31, 1
vpaddq ymm0, ymm0, ymm31
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15360], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15104], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+15648], 228
vmovdqa64 ymm31, ymm1
vpsllq ymm31, ymm31, 1
vpaddq ymm1, ymm1, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15392], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15136], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+15680], 228
vmovdqa64 ymm31, ymm2
vpsllq ymm31, ymm31, 1
vpaddq ymm2, ymm2, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15424], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15168], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+15712], 228
vmovdqa64 ymm31, ymm3
vpsllq ymm31, ymm31, 1
vpaddq ymm3, ymm3, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15456], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15200], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+15744], 228
vmovdqa64 ymm31, ymm4
vpsllq ymm31, ymm31, 1
vpaddq ymm4, ymm4, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15488], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15232], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+15776], 228
vmovdqa64 ymm31, ymm5
vpsllq ymm31, ymm31, 1
vpaddq ymm5, ymm5, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15520], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15264], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+15808], 228
vmovdqa64 ymm31, ymm6
vpsllq ymm31, ymm31, 1
vpaddq ymm6, ymm6, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15552], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15296], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+15840], 228
vmovdqa64 ymm31, ymm7
vpsllq ymm31, ymm31, 1
vpaddq ymm7, ymm7, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15584], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15328], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
vmovdqa64 ymm8, ymm0
vmovdqa64 ymm9, ymm1
vmovdqa64 ymm10, ymm2
vmovdqa64 ymm11, ymm3
vmovdqa64 ymm12, ymm4
vmovdqa64 ymm13, ymm5
vmovdqa64 ymm14, ymm6
vmovdqa64 ymm15, ymm7
call 54f
vmovdqu64 YMMWORD PTR [rdi+15872], ymm0
vmovdqu64 YMMWORD PTR [rdi+15904], ymm1
vmovdqu64 YMMWORD PTR [rdi+15936], ymm2
vmovdqu64 YMMWORD PTR [rdi+15968], ymm3
vmovdqu64 YMMWORD PTR [rdi+16000], ymm4
vmovdqu64 YMMWORD PTR [rdi+16032], ymm5
vmovdqu64 YMMWORD PTR [rdi+16064], ymm6
vmovdqu64 YMMWORD PTR [rdi+16096], ymm7
mov eax, 6
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+15616], 248
vmovdqa64 ymm31, ymm0
vpsllq ymm31, ymm31, 1
vpaddq ymm0, ymm0, ymm31
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15360], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15616], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+15648], 248
vmovdqa64 ymm31, ymm1
vpsllq ymm31, ymm31, 1
vpaddq ymm1, ymm1, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15392], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15648], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+15680], 248
vmovdqa64 ymm31, ymm2
vpsllq ymm31, ymm31, 1
vpaddq ymm2, ymm2, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15424], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15680], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+15712], 248
vmovdqa64 ymm31, ymm3
vpsllq ymm31, ymm31, 1
vpaddq ymm3, ymm3, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15456], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15712], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+15744], 248
vmovdqa64 ymm31, ymm4
vpsllq ymm31, ymm31, 1
vpaddq ymm4, ymm4, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15488], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15744], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+15776], 248
vmovdqa64 ymm31, ymm5
vpsllq ymm31, ymm31, 1
vpaddq ymm5, ymm5, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15520], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15776], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+15808], 248
vmovdqa64 ymm31, ymm6
vpsllq ymm31, ymm31, 1
vpaddq ymm6, ymm6, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15552], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15808], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+15840], 248
vmovdqa64 ymm31, ymm7
vpsllq ymm31, ymm31, 1
vpaddq ymm7, ymm7, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15584], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15840], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+15616], 248
vmovdqa64 ymm31, ymm8
vpsllq ymm31, ymm31, 1
vpaddq ymm8, ymm8, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15360], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18944], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+15648], 248
vmovdqa64 ymm31, ymm9
vpsllq ymm31, ymm31, 1
vpaddq ymm9, ymm9, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15392], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+18976], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+15680], 248
vmovdqa64 ymm31, ymm10
vpsllq ymm31, ymm31, 1
vpaddq ymm10, ymm10, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15424], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19008], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+15712], 248
vmovdqa64 ymm31, ymm11
vpsllq ymm31, ymm31, 1
vpaddq ymm11, ymm11, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15456], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19040], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+15744], 248
vmovdqa64 ymm31, ymm12
vpsllq ymm31, ymm31, 1
vpaddq ymm12, ymm12, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15488], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19072], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+15776], 248
vmovdqa64 ymm31, ymm13
vpsllq ymm31, ymm31, 1
vpaddq ymm13, ymm13, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15520], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19104], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+15808], 248
vmovdqa64 ymm31, ymm14
vpsllq ymm31, ymm31, 1
vpaddq ymm14, ymm14, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15552], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19136], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+15840], 248
vmovdqa64 ymm31, ymm15
vpsllq ymm31, ymm31, 1
vpaddq ymm15, ymm15, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15584], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+19168], 100
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+16128], ymm0
vmovdqu64 YMMWORD PTR [rdi+16160], ymm1
vmovdqu64 YMMWORD PTR [rdi+16192], ymm2
vmovdqu64 YMMWORD PTR [rdi+16224], ymm3
vmovdqu64 YMMWORD PTR [rdi+16256], ymm4
vmovdqu64 YMMWORD PTR [rdi+16288], ymm5
vmovdqu64 YMMWORD PTR [rdi+16320], ymm6
vmovdqu64 YMMWORD PTR [rdi+16352], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+15872]
vmovdqu64 ymm1, YMMWORD PTR [rdi+15904]
vmovdqu64 ymm2, YMMWORD PTR [rdi+15936]
vmovdqu64 ymm3, YMMWORD PTR [rdi+15968]
vmovdqu64 ymm4, YMMWORD PTR [rdi+16000]
vmovdqu64 ymm5, YMMWORD PTR [rdi+16032]
vmovdqu64 ymm6, YMMWORD PTR [rdi+16064]
vmovdqu64 ymm7, YMMWORD PTR [rdi+16096]
mov eax, 3
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+15616], 228
vmovdqa64 ymm31, ymm8
vpsllq ymm31, ymm31, 1
vpaddq ymm8, ymm8, ymm31
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15360], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15104], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+15648], 228
vmovdqa64 ymm31, ymm9
vpsllq ymm31, ymm31, 1
vpaddq ymm9, ymm9, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15392], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15136], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+15680], 228
vmovdqa64 ymm31, ymm10
vpsllq ymm31, ymm31, 1
vpaddq ymm10, ymm10, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15424], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15168], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+15712], 228
vmovdqa64 ymm31, ymm11
vpsllq ymm31, ymm31, 1
vpaddq ymm11, ymm11, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15456], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15200], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+15744], 228
vmovdqa64 ymm31, ymm12
vpsllq ymm31, ymm31, 1
vpaddq ymm12, ymm12, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15488], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15232], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+15776], 228
vmovdqa64 ymm31, ymm13
vpsllq ymm31, ymm31, 1
vpaddq ymm13, ymm13, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15520], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15264], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+15808], 228
vmovdqa64 ymm31, ymm14
vpsllq ymm31, ymm31, 1
vpaddq ymm14, ymm14, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15552], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15296], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+15840], 228
vmovdqa64 ymm31, ymm15
vpsllq ymm31, ymm31, 1
vpaddq ymm15, ymm15, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15584], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+15328], 164
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+21504], ymm0
vmovdqu64 YMMWORD PTR [rdi+21536], ymm1
vmovdqu64 YMMWORD PTR [rdi+21568], ymm2
vmovdqu64 YMMWORD PTR [rdi+21600], ymm3
vmovdqu64 YMMWORD PTR [rdi+21632], ymm4
vmovdqu64 YMMWORD PTR [rdi+21664], ymm5
vmovdqu64 YMMWORD PTR [rdi+21696], ymm6
vmovdqu64 YMMWORD PTR [rdi+21728], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+16128]
vmovdqu64 ymm1, YMMWORD PTR [rdi+16160]
vmovdqu64 ymm2, YMMWORD PTR [rdi+16192]
vmovdqu64 ymm3, YMMWORD PTR [rdi+16224]
vmovdqu64 ymm4, YMMWORD PTR [rdi+16256]
vmovdqu64 ymm5, YMMWORD PTR [rdi+16288]
vmovdqu64 ymm6, YMMWORD PTR [rdi+16320]
vmovdqu64 ymm7, YMMWORD PTR [rdi+16352]
mov eax, 6
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+15616], 248
vmovdqa64 ymm31, ymm8
vpsllq ymm31, ymm31, 1
vpaddq ymm8, ymm8, ymm31
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15360], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16128], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+15648], 248
vmovdqa64 ymm31, ymm9
vpsllq ymm31, ymm31, 1
vpaddq ymm9, ymm9, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15392], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16160], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+15680], 248
vmovdqa64 ymm31, ymm10
vpsllq ymm31, ymm31, 1
vpaddq ymm10, ymm10, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15424], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16192], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+15712], 248
vmovdqa64 ymm31, ymm11
vpsllq ymm31, ymm31, 1
vpaddq ymm11, ymm11, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15456], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16224], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+15744], 248
vmovdqa64 ymm31, ymm12
vpsllq ymm31, ymm31, 1
vpaddq ymm12, ymm12, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15488], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16256], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+15776], 248
vmovdqa64 ymm31, ymm13
vpsllq ymm31, ymm31, 1
vpaddq ymm13, ymm13, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15520], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16288], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+15808], 248
vmovdqa64 ymm31, ymm14
vpsllq ymm31, ymm31, 1
vpaddq ymm14, ymm14, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15552], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16320], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+15840], 248
vmovdqa64 ymm31, ymm15
vpsllq ymm31, ymm31, 1
vpaddq ymm15, ymm15, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+15584], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16352], 228
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+21760], ymm0
vmovdqu64 YMMWORD PTR [rdi+21792], ymm1
vmovdqu64 YMMWORD PTR [rdi+21824], ymm2
vmovdqu64 YMMWORD PTR [rdi+21856], ymm3
vmovdqu64 YMMWORD PTR [rdi+21888], ymm4
vmovdqu64 YMMWORD PTR [rdi+21920], ymm5
vmovdqu64 YMMWORD PTR [rdi+21952], ymm6
vmovdqu64 YMMWORD PTR [rdi+21984], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+20480], 160
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20224], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20480], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+20512], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20256], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20512], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+20544], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20288], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20544], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+20576], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20320], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20576], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+20608], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20352], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20608], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+20640], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20384], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20640], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+20672], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20416], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20672], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+20704], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20448], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20704], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
mov eax, 5
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+15872], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21504], 96
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+15904], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21536], 96
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+15936], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21568], 96
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+15968], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21600], 96
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+16000], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21632], 96
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+16032], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21664], 96
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+16064], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21696], 96
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+16096], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21728], 96
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+22016], ymm0
vmovdqu64 YMMWORD PTR [rdi+22048], ymm1
vmovdqu64 YMMWORD PTR [rdi+22080], ymm2
vmovdqu64 YMMWORD PTR [rdi+22112], ymm3
vmovdqu64 YMMWORD PTR [rdi+22144], ymm4
vmovdqu64 YMMWORD PTR [rdi+22176], ymm5
vmovdqu64 YMMWORD PTR [rdi+22208], ymm6
vmovdqu64 YMMWORD PTR [rdi+22240], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+20736], 160
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20480], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20736], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+20768], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20512], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20768], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+20800], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20544], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20800], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+20832], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20576], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20832], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+20864], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20608], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20864], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+20896], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20640], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20896], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+20928], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20672], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20928], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+20960], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20704], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20960], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
mov eax, 5
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+15872], 246
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21504], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+15904], 246
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21536], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+15936], 246
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21568], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+15968], 246
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21600], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+16000], 246
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21632], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+16032], 246
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21664], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+16064], 246
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21696], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+16096], 246
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21728], 232
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+22272], ymm0
vmovdqu64 YMMWORD PTR [rdi+22304], ymm1
vmovdqu64 YMMWORD PTR [rdi+22336], ymm2
vmovdqu64 YMMWORD PTR [rdi+22368], ymm3
vmovdqu64 YMMWORD PTR [rdi+22400], ymm4
vmovdqu64 YMMWORD PTR [rdi+22432], ymm5
vmovdqu64 YMMWORD PTR [rdi+22464], ymm6
vmovdqu64 YMMWORD PTR [rdi+22496], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+20992], 160
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20736], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+20992], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+21024], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20768], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21024], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+21056], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20800], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21056], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+21088], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20832], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21088], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+21120], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20864], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21120], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+21152], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20896], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21152], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+21184], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20928], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21184], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+21216], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+20960], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21216], 212
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7, ymm7, ymm30
mov eax, 5
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+16128], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21760], 96
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+16160], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21792], 96
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+16192], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21824], 96
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+16224], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21856], 96
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+16256], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21888], 96
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+16288], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21920], 96
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+16320], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21952], 96
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+16352], 212
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+21984], 96
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+22528], ymm0
vmovdqu64 YMMWORD PTR [rdi+22560], ymm1
vmovdqu64 YMMWORD PTR [rdi+22592], ymm2
vmovdqu64 YMMWORD PTR [rdi+22624], ymm3
vmovdqu64 YMMWORD PTR [rdi+22656], ymm4
vmovdqu64 YMMWORD PTR [rdi+22688], ymm5
vmovdqu64 YMMWORD PTR [rdi+22720], ymm6
vmovdqu64 YMMWORD PTR [rdi+22752], ymm7
mov eax, 9
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+20992], 231
vmovdqa64 ymm31, ymm0
vpsllq ymm31, ymm31, 1
vpaddq ymm0, ymm0, ymm31
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21248], 224
vpaddq ymm0, ymm0, ymm30
mov eax, 12
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21760], 244
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+21024], 231
vmovdqa64 ymm31, ymm1
vpsllq ymm31, ymm31, 1
vpaddq ymm1, ymm1, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21280], 224
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21792], 244
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+21056], 231
vmovdqa64 ymm31, ymm2
vpsllq ymm31, ymm31, 1
vpaddq ymm2, ymm2, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21312], 224
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21824], 244
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+21088], 231
vmovdqa64 ymm31, ymm3
vpsllq ymm31, ymm31, 1
vpaddq ymm3, ymm3, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21344], 224
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21856], 244
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+21120], 231
vmovdqa64 ymm31, ymm4
vpsllq ymm31, ymm31, 1
vpaddq ymm4, ymm4, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21376], 224
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21888], 244
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+21152], 231
vmovdqa64 ymm31, ymm5
vpsllq ymm31, ymm31, 1
vpaddq ymm5, ymm5, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21408], 224
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21920], 244
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+21184], 231
vmovdqa64 ymm31, ymm6
vpsllq ymm31, ymm31, 1
vpaddq ymm6, ymm6, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21440], 224
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21952], 244
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+21216], 231
vmovdqa64 ymm31, ymm7
vpsllq ymm31, ymm31, 1
vpaddq ymm7, ymm7, ymm31
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21472], 224
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+21984], 244
vpaddq ymm7, ymm7, ymm30
mov eax, 13
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+16128], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21760], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+16160], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21792], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+16192], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21824], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+16224], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21856], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+16256], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21888], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+16288], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21920], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+16320], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21952], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+16352], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21984], 232
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+22784], ymm0
vmovdqu64 YMMWORD PTR [rdi+22816], ymm1
vmovdqu64 YMMWORD PTR [rdi+22848], ymm2
vmovdqu64 YMMWORD PTR [rdi+22880], ymm3
vmovdqu64 YMMWORD PTR [rdi+22912], ymm4
vmovdqu64 YMMWORD PTR [rdi+22944], ymm5
vmovdqu64 YMMWORD PTR [rdi+22976], ymm6
vmovdqu64 YMMWORD PTR [rdi+23008], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+22528], 230
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22016], 244
vpaddq ymm0, ymm0, ymm30
mov eax, 11
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22528], 236
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22272], 212
vpsubq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22528], 100
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+80384]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+22560], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22048], 244
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22560], 236
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22304], 212
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22560], 100
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+80416]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+22592], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22080], 244
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22592], 236
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22336], 212
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22592], 100
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+80448]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+22624], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22112], 244
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22624], 236
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22368], 212
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22624], 100
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+80480]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+22656], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22144], 244
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22656], 236
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22400], 212
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22656], 100
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+80512]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+22688], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22176], 244
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22688], 236
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22432], 212
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22688], 100
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+80544]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+22720], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22208], 244
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22720], 236
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22464], 212
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22720], 100
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+80576]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+22752], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22240], 244
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22752], 236
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22496], 212
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22752], 100
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+80608]
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+22272], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22528], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22016], 170
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22528], 196
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+80640]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+22304], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22560], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22048], 170
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22560], 196
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+80672]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+22336], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22592], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22080], 170
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22592], 196
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+80704]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+22368], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22624], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22112], 170
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22624], 196
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+80736]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+22400], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22656], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22144], 170
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22656], 196
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+80768]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+22432], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22688], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22176], 170
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22688], 196
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+80800]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+22464], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22720], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22208], 170
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22720], 196
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+80832]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+22496], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22752], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22240], 170
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22752], 196
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+80864]
call 54f
vmovdqu64 YMMWORD PTR [rdi+23040], ymm0
vmovdqu64 YMMWORD PTR [rdi+23072], ymm1
vmovdqu64 YMMWORD PTR [rdi+23104], ymm2
vmovdqu64 YMMWORD PTR [rdi+23136], ymm3
vmovdqu64 YMMWORD PTR [rdi+23168], ymm4
vmovdqu64 YMMWORD PTR [rdi+23200], ymm5
vmovdqu64 YMMWORD PTR [rdi+23232], ymm6
vmovdqu64 YMMWORD PTR [rdi+23264], ymm7
mov eax, 12
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+23040], 148
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23040], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22272], 228
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22016], 236
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+80896]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+23072], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23072], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22304], 228
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22048], 236
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+80928]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+23104], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23104], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22336], 228
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22080], 236
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+80960]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+23136], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23136], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22368], 228
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22112], 236
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+80992]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+23168], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23168], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22400], 228
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22144], 236
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+81024]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+23200], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23200], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22432], 228
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22176], 236
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+81056]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+23232], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23232], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22464], 228
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22208], 236
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+81088]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+23264], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23264], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22496], 228
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22240], 236
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+81120]
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+23040], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23040], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22528], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22528], 224
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+81152]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+23072], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23072], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22560], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22560], 224
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+81184]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+23104], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23104], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22592], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22592], 224
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+81216]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+23136], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23136], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22624], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22624], 224
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+81248]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+23168], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23168], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22656], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22656], 224
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+81280]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+23200], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23200], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22688], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22688], 224
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+81312]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+23232], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23232], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22720], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22720], 224
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+81344]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+23264], 148
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23264], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22752], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22752], 224
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+81376]
call 54f
vmovdqu64 YMMWORD PTR [rdi+23296], ymm0
vmovdqu64 YMMWORD PTR [rdi+23328], ymm1
vmovdqu64 YMMWORD PTR [rdi+23360], ymm2
vmovdqu64 YMMWORD PTR [rdi+23392], ymm3
vmovdqu64 YMMWORD PTR [rdi+23424], ymm4
vmovdqu64 YMMWORD PTR [rdi+23456], ymm5
vmovdqu64 YMMWORD PTR [rdi+23488], ymm6
vmovdqu64 YMMWORD PTR [rdi+23520], ymm7
mov eax, 7
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+23296], 192
mov eax, 8
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23040], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+23328], 192
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23072], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+23360], 192
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23104], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+23392], 192
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23136], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+23424], 192
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23168], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+23456], 192
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23200], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+23488], 192
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23232], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+23520], 192
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23264], 228
vpaddq ymm7, ymm7, ymm30
mov eax, 10
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+23040], 224
mov eax, 1
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22528], 230
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22528], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22272], 196
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22016], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+23072], 224
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22560], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22560], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22304], 196
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22048], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+23104], 224
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22592], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22592], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22336], 196
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22080], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+23136], 224
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22624], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22624], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22368], 196
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22112], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+23168], 224
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22656], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22656], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22400], 196
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22144], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+23200], 224
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22688], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22688], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22432], 196
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22176], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+23232], 224
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22720], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22720], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22464], 196
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22208], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+23264], 224
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22752], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22752], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22496], 196
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+22240], 228
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+23552], ymm0
vmovdqu64 YMMWORD PTR [rdi+23584], ymm1
vmovdqu64 YMMWORD PTR [rdi+23616], ymm2
vmovdqu64 YMMWORD PTR [rdi+23648], ymm3
vmovdqu64 YMMWORD PTR [rdi+23680], ymm4
vmovdqu64 YMMWORD PTR [rdi+23712], ymm5
vmovdqu64 YMMWORD PTR [rdi+23744], ymm6
vmovdqu64 YMMWORD PTR [rdi+23776], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+23296], 225
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23040], 212
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23552], 100
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+23328], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23072], 212
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23584], 100
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+23360], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23104], 212
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23616], 100
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+23392], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23136], 212
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23648], 100
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+23424], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23168], 212
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23680], 100
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+23456], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23200], 212
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23712], 100
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+23488], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23232], 212
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23744], 100
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+23520], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23264], 212
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23776], 100
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+23296], 229
mov eax, 2
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23040], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23296], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22528], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22528], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23552], 196
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+81408]
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+23328], 229
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23072], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23328], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22560], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22560], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23584], 196
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+81440]
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+23360], 229
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23104], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23360], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22592], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22592], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23616], 196
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+81472]
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+23392], 229
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23136], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23392], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22624], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22624], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23648], 196
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+81504]
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+23424], 229
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23168], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23424], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22656], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22656], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23680], 196
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+81536]
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+23456], 229
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23200], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23456], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22688], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22688], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23712], 196
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+81568]
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+23488], 229
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23232], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23488], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22720], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22720], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23744], 196
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+81600]
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+23520], 229
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23264], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23520], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22752], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22752], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23776], 196
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+81632]
call 54f
vmovdqu64 YMMWORD PTR [rdi+23808], ymm0
vmovdqu64 YMMWORD PTR [rdi+23840], ymm1
vmovdqu64 YMMWORD PTR [rdi+23872], ymm2
vmovdqu64 YMMWORD PTR [rdi+23904], ymm3
vmovdqu64 YMMWORD PTR [rdi+23936], ymm4
vmovdqu64 YMMWORD PTR [rdi+23968], ymm5
vmovdqu64 YMMWORD PTR [rdi+24000], ymm6
vmovdqu64 YMMWORD PTR [rdi+24032], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+23040], 246
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23552], 100
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+23072], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23584], 100
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+23104], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23616], 100
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+23136], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23648], 100
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+23168], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23680], 100
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+23200], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23712], 100
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+23232], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23744], 100
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+23264], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23776], 100
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+23296], 231
vpsllq ymm8, ymm8, 1
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22272], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22016], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23552], 244
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22528], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23552], 198
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22528], 228
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+81664]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+23328], 231
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22304], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22048], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23584], 244
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22560], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23584], 198
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22560], 228
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+81696]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+23360], 231
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22336], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22080], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23616], 244
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22592], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23616], 198
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22592], 228
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+81728]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+23392], 231
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22368], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22112], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23648], 244
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22624], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23648], 198
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22624], 228
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+81760]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+23424], 231
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22400], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22144], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23680], 244
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22656], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23680], 198
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22656], 228
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+81792]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+23456], 231
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22432], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22176], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23712], 244
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22688], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23712], 198
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22688], 228
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+81824]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+23488], 231
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22464], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22208], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23744], 244
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22720], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23744], 198
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22720], 228
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+81856]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+23520], 231
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22496], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22240], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23776], 244
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22752], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23776], 198
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+22752], 228
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+81888]
call 54f
vmovdqu64 YMMWORD PTR [rdi+24064], ymm0
vmovdqu64 YMMWORD PTR [rdi+24096], ymm1
vmovdqu64 YMMWORD PTR [rdi+24128], ymm2
vmovdqu64 YMMWORD PTR [rdi+24160], ymm3
vmovdqu64 YMMWORD PTR [rdi+24192], ymm4
vmovdqu64 YMMWORD PTR [rdi+24224], ymm5
vmovdqu64 YMMWORD PTR [rdi+24256], ymm6
vmovdqu64 YMMWORD PTR [rdi+24288], ymm7
mov eax, 12
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+22784], 68
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23296], 229
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23552], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+22816], 68
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23328], 229
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23584], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+22848], 68
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23360], 229
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23616], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+22880], 68
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23392], 229
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23648], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+22912], 68
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23424], 229
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23680], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+22944], 68
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23456], 229
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23712], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+22976], 68
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23488], 229
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23744], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+23008], 68
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23520], 229
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23776], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+23808], 228
vpsllq ymm8, ymm8, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22016], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23296], 196
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23808], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23552], 230
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22272], 228
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+81920]
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+23840], 228
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22048], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23328], 196
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23840], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23584], 230
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22304], 228
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+81952]
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+23872], 228
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22080], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23360], 196
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23872], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23616], 230
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22336], 228
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+81984]
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+23904], 228
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22112], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23392], 196
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23904], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23648], 230
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22368], 228
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+82016]
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+23936], 228
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22144], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23424], 196
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23936], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23680], 230
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22400], 228
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+82048]
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+23968], 228
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22176], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23456], 196
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23968], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23712], 230
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22432], 228
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+82080]
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+24000], 228
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22208], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23488], 196
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+24000], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23744], 230
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22464], 228
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+82112]
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+24032], 228
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22240], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23520], 196
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+24032], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23776], 230
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22496], 228
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+82144]
call 54f
vmovdqu64 YMMWORD PTR [rdi+24320], ymm0
vmovdqu64 YMMWORD PTR [rdi+24352], ymm1
vmovdqu64 YMMWORD PTR [rdi+24384], ymm2
vmovdqu64 YMMWORD PTR [rdi+24416], ymm3
vmovdqu64 YMMWORD PTR [rdi+24448], ymm4
vmovdqu64 YMMWORD PTR [rdi+24480], ymm5
vmovdqu64 YMMWORD PTR [rdi+24512], ymm6
vmovdqu64 YMMWORD PTR [rdi+24544], ymm7
mov eax, 12
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+22272], 228
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21760], 231
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22784], 232
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+22304], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21792], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22816], 232
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+22336], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21824], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22848], 232
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+22368], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21856], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22880], 232
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+22400], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21888], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22912], 232
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+22432], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21920], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22944], 232
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+22464], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21952], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22976], 232
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+22496], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+21984], 231
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23008], 232
vpaddq ymm7, ymm7, ymm30
mov eax, 5
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+23296], 196
mov eax, 10
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23808], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+23328], 196
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23840], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+23360], 196
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23872], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+23392], 196
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23904], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+23424], 196
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23936], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+23456], 196
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23968], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+23488], 196
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+24000], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+23520], 196
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+24032], 100
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+24576], ymm0
vmovdqu64 YMMWORD PTR [rdi+24608], ymm1
vmovdqu64 YMMWORD PTR [rdi+24640], ymm2
vmovdqu64 YMMWORD PTR [rdi+24672], ymm3
vmovdqu64 YMMWORD PTR [rdi+24704], ymm4
vmovdqu64 YMMWORD PTR [rdi+24736], ymm5
vmovdqu64 YMMWORD PTR [rdi+24768], ymm6
vmovdqu64 YMMWORD PTR [rdi+24800], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+22016]
vmovdqu64 ymm1, YMMWORD PTR [rdi+22048]
vmovdqu64 ymm2, YMMWORD PTR [rdi+22080]
vmovdqu64 ymm3, YMMWORD PTR [rdi+22112]
vmovdqu64 ymm4, YMMWORD PTR [rdi+22144]
vmovdqu64 ymm5, YMMWORD PTR [rdi+22176]
vmovdqu64 ymm6, YMMWORD PTR [rdi+22208]
vmovdqu64 ymm7, YMMWORD PTR [rdi+22240]
mov eax, 13
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+23296], 228
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23808], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+23328], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23840], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+23360], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23872], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+23392], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23904], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+23424], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23936], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+23456], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23968], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+23488], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24000], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+23520], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24032], 228
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+24832], ymm0
vmovdqu64 YMMWORD PTR [rdi+24864], ymm1
vmovdqu64 YMMWORD PTR [rdi+24896], ymm2
vmovdqu64 YMMWORD PTR [rdi+24928], ymm3
vmovdqu64 YMMWORD PTR [rdi+24960], ymm4
vmovdqu64 YMMWORD PTR [rdi+24992], ymm5
vmovdqu64 YMMWORD PTR [rdi+25024], ymm6
vmovdqu64 YMMWORD PTR [rdi+25056], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+23296], 246
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23808], 232
vpaddq ymm29, ymm29, ymm30
mov eax, 8
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24064], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23552], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23808], 236
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24064], 100
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25088], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+23328], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23840], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24096], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23584], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23840], 236
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24096], 100
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25120], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+23360], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23872], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24128], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23616], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23872], 236
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24128], 100
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25152], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+23392], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23904], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24160], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23648], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23904], 236
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24160], 100
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25184], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+23424], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23936], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24192], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23680], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23936], 236
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24192], 100
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25216], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+23456], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23968], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24224], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23712], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23968], 236
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24224], 100
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25248], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+23488], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24000], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24256], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23744], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24000], 236
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24256], 100
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25280], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+23520], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24032], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24288], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23776], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24032], 236
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24288], 100
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25312], ymm29
mov eax, 1
kmovw k4, eax
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+23552], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24064], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24064], 236
vpaddq ymm29, ymm29, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23808], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24320], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24320], 100
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23552], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25344], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+23584], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24096], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24096], 236
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23840], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24352], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24352], 100
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23584], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25376], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+23616], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24128], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24128], 236
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23872], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24384], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24384], 100
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23616], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25408], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+23648], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24160], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24160], 236
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23904], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24416], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24416], 100
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23648], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25440], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+23680], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24192], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24192], 236
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23936], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24448], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24448], 100
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23680], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25472], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+23712], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24224], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24224], 236
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23968], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24480], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24480], 100
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23712], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25504], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+23744], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24256], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24256], 236
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+24000], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24512], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24512], 100
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23744], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25536], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+23776], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24288], 232
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+24288], 236
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+24032], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24544], 36
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+24544], 100
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23776], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25568], ymm29
mov eax, 3
kmovw k6, eax
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24320], 238
mov eax, 12
kmovw k7, eax
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24576], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25600], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24352], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24608], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25632], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24384], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24640], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25664], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24416], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24672], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25696], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24448], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24704], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25728], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24480], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24736], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25760], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24512], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24768], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25792], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24544], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24800], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25824], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24576], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24832], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25856], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24608], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24864], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25888], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24640], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24896], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25920], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24672], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24928], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25952], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24704], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24960], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+25984], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24736], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+24992], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+26016], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24768], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+25024], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+26048], ymm29
vpermq ymm29{{k6}}{{z}}, YMMWORD PTR [rdi+24800], 238
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+25056], 68
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+26080], ymm29
mov eax, 13
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+25088], 228
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25344], 232
vpaddq ymm0, ymm0, ymm30
vpermq ymm30, YMMWORD PTR [rdi+25856], 232
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+82176]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+25120], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25376], 232
vpaddq ymm1, ymm1, ymm30
vpermq ymm30, YMMWORD PTR [rdi+25888], 232
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+82208]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+25152], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25408], 232
vpaddq ymm2, ymm2, ymm30
vpermq ymm30, YMMWORD PTR [rdi+25920], 232
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+82240]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+25184], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25440], 232
vpaddq ymm3, ymm3, ymm30
vpermq ymm30, YMMWORD PTR [rdi+25952], 232
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+82272]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+25216], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25472], 232
vpaddq ymm4, ymm4, ymm30
vpermq ymm30, YMMWORD PTR [rdi+25984], 232
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+82304]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+25248], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25504], 232
vpaddq ymm5, ymm5, ymm30
vpermq ymm30, YMMWORD PTR [rdi+26016], 232
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+82336]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+25280], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25536], 232
vpaddq ymm6, ymm6, ymm30
vpermq ymm30, YMMWORD PTR [rdi+26048], 232
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+82368]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+25312], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25568], 232
vpaddq ymm7, ymm7, ymm30
vpermq ymm30, YMMWORD PTR [rdi+26080], 232
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+82400]
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+25344], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25088], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm30, YMMWORD PTR [rdi+25856], 232
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+82176]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+25376], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25120], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30, YMMWORD PTR [rdi+25888], 232
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+82208]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+25408], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25152], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30, YMMWORD PTR [rdi+25920], 232
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+82240]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+25440], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25184], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30, YMMWORD PTR [rdi+25952], 232
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+82272]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+25472], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25216], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30, YMMWORD PTR [rdi+25984], 232
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+82304]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+25504], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25248], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30, YMMWORD PTR [rdi+26016], 232
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+82336]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+25536], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25280], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30, YMMWORD PTR [rdi+26048], 232
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+82368]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+25568], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25312], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30, YMMWORD PTR [rdi+26080], 232
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+82400]
call 54f
vmovdqu64 YMMWORD PTR [rdi+26112], ymm0
vmovdqu64 YMMWORD PTR [rdi+26144], ymm1
vmovdqu64 YMMWORD PTR [rdi+26176], ymm2
vmovdqu64 YMMWORD PTR [rdi+26208], ymm3
vmovdqu64 YMMWORD PTR [rdi+26240], ymm4
vmovdqu64 YMMWORD PTR [rdi+26272], ymm5
vmovdqu64 YMMWORD PTR [rdi+26304], ymm6
vmovdqu64 YMMWORD PTR [rdi+26336], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+26112], 36
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25088], 196
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25856], 196
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+79872]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+26144], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25120], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25888], 196
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+79904]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+26176], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25152], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25920], 196
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+79936]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+26208], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25184], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25952], 196
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+79968]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+26240], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25216], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25984], 196
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+80000]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+26272], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25248], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26016], 196
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+80032]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+26304], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25280], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26048], 196
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+80064]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+26336], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25312], 196
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26080], 196
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+80096]
mov eax, 10
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+25344], 160
mov eax, 1
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25088], 230
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26112], 212
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+25856], 162
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+82432]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+25376], 160
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25120], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26144], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+25888], 162
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+82464]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+25408], 160
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25152], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26176], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+25920], 162
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+82496]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+25440], 160
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25184], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26208], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+25952], 162
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+82528]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+25472], 160
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25216], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26240], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+25984], 162
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+82560]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+25504], 160
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25248], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26272], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26016], 162
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+82592]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+25536], 160
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25280], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26304], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26048], 162
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+82624]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+25568], 160
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25312], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26336], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26080], 162
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+82656]
call 54f
vmovdqu64 YMMWORD PTR [rdi+26368], ymm0
vmovdqu64 YMMWORD PTR [rdi+26400], ymm1
vmovdqu64 YMMWORD PTR [rdi+26432], ymm2
vmovdqu64 YMMWORD PTR [rdi+26464], ymm3
vmovdqu64 YMMWORD PTR [rdi+26496], ymm4
vmovdqu64 YMMWORD PTR [rdi+26528], ymm5
vmovdqu64 YMMWORD PTR [rdi+26560], ymm6
vmovdqu64 YMMWORD PTR [rdi+26592], ymm7
mov eax, 14
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+25856], 212
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26368], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 10
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25088], 228
vpsubq ymm0, ymm0, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25344], 212
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+82688]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+25888], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26400], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25120], 228
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25376], 212
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+82720]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+25920], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26432], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25152], 228
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25408], 212
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+82752]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+25952], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26464], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25184], 228
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25440], 212
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+82784]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+25984], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26496], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25216], 228
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25472], 212
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+82816]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+26016], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26528], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25248], 228
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25504], 212
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+82848]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+26048], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26560], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25280], 228
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25536], 212
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+82880]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+26080], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26592], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25312], 228
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25568], 212
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+82912]
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+26368], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25344], 230
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25856], 230
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+82944]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+26400], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25376], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25888], 230
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+82976]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+26432], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25408], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25920], 230
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+83008]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+26464], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25440], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25952], 230
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+83040]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+26496], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25472], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25984], 230
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+83072]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+26528], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25504], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26016], 230
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+83104]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+26560], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25536], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26048], 230
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+83136]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+26592], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25568], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26080], 230
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+83168]
call 54f
vmovdqu64 YMMWORD PTR [rdi+26624], ymm0
vmovdqu64 YMMWORD PTR [rdi+26656], ymm1
vmovdqu64 YMMWORD PTR [rdi+26688], ymm2
vmovdqu64 YMMWORD PTR [rdi+26720], ymm3
vmovdqu64 YMMWORD PTR [rdi+26752], ymm4
vmovdqu64 YMMWORD PTR [rdi+26784], ymm5
vmovdqu64 YMMWORD PTR [rdi+26816], ymm6
vmovdqu64 YMMWORD PTR [rdi+26848], ymm7
mov eax, 1
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+26624], 228
vpsllq ymm0, ymm0, 1
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25856], 236
vpaddq ymm0, ymm0, ymm30
mov eax, 10
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25344], 108
vpsubq ymm0, ymm0, ymm30
mov eax, 12
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25856], 84
vpsubq ymm0, ymm0, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25088], 212
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+83200]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+26656], 228
vpsllq ymm1, ymm1, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25888], 236
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25376], 108
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25888], 84
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25120], 212
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+83232]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+26688], 228
vpsllq ymm2, ymm2, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25920], 236
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25408], 108
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25920], 84
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25152], 212
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+83264]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+26720], 228
vpsllq ymm3, ymm3, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25952], 236
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25440], 108
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25952], 84
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25184], 212
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+83296]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+26752], 228
vpsllq ymm4, ymm4, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25984], 236
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25472], 108
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25984], 84
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25216], 212
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+83328]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+26784], 228
vpsllq ymm5, ymm5, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26016], 236
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25504], 108
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26016], 84
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25248], 212
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+83360]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+26816], 228
vpsllq ymm6, ymm6, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26048], 236
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25536], 108
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26048], 84
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25280], 212
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+83392]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+26848], 228
vpsllq ymm7, ymm7, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26080], 236
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25568], 108
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26080], 84
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25312], 212
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+83424]
mov eax, 14
kmovw k6, eax
vpermq ymm8{{k6}}{{z}}, YMMWORD PTR [rdi+26368], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26624], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k6}}{{z}}, YMMWORD PTR [rdi+26400], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26656], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k6}}{{z}}, YMMWORD PTR [rdi+26432], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26688], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k6}}{{z}}, YMMWORD PTR [rdi+26464], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26720], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k6}}{{z}}, YMMWORD PTR [rdi+26496], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26752], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k6}}{{z}}, YMMWORD PTR [rdi+26528], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26784], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k6}}{{z}}, YMMWORD PTR [rdi+26560], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26816], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k6}}{{z}}, YMMWORD PTR [rdi+26592], 144
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26848], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+26880], ymm0
vmovdqu64 YMMWORD PTR [rdi+26912], ymm1
vmovdqu64 YMMWORD PTR [rdi+26944], ymm2
vmovdqu64 YMMWORD PTR [rdi+26976], ymm3
vmovdqu64 YMMWORD PTR [rdi+27008], ymm4
vmovdqu64 YMMWORD PTR [rdi+27040], ymm5
vmovdqu64 YMMWORD PTR [rdi+27072], ymm6
vmovdqu64 YMMWORD PTR [rdi+27104], ymm7
mov eax, 4
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+26624], 212
mov eax, 8
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26880], 36
vpaddq ymm0, ymm0, ymm30
mov eax, 3
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25856], 239
vpsubq ymm0, ymm0, ymm30
mov eax, 1
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25088], 231
vpsubq ymm0, ymm0, ymm30
mov eax, 2
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25344], 236
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+83456]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+26656], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26912], 36
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25888], 239
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25120], 231
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25376], 236
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+83488]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+26688], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26944], 36
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25920], 239
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25152], 231
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25408], 236
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+83520]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+26720], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26976], 36
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25952], 239
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25184], 231
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25440], 236
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+83552]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+26752], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27008], 36
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25984], 239
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25216], 231
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25472], 236
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+83584]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+26784], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27040], 36
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26016], 239
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25248], 231
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25504], 236
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+83616]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+26816], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27072], 36
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26048], 239
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25280], 231
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25536], 236
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+83648]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+26848], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27104], 36
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26080], 239
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25312], 231
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25568], 236
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+83680]
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+26368], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26624], 212
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25088], 36
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25856], 36
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83712]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+26400], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26656], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25120], 36
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25888], 36
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+83744]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+26432], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26688], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25152], 36
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25920], 36
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+83776]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+26464], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26720], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25184], 36
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25952], 36
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+83808]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+26496], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26752], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25216], 36
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25984], 36
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+83840]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+26528], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26784], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25248], 36
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26016], 36
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+83872]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+26560], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26816], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25280], 36
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26048], 36
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+83904]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+26592], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+26848], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25312], 36
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26080], 36
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+83936]
call 54f
vmovdqu64 YMMWORD PTR [rdi+27136], ymm0
vmovdqu64 YMMWORD PTR [rdi+27168], ymm1
vmovdqu64 YMMWORD PTR [rdi+27200], ymm2
vmovdqu64 YMMWORD PTR [rdi+27232], ymm3
vmovdqu64 YMMWORD PTR [rdi+27264], ymm4
vmovdqu64 YMMWORD PTR [rdi+27296], ymm5
vmovdqu64 YMMWORD PTR [rdi+27328], ymm6
vmovdqu64 YMMWORD PTR [rdi+27360], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+26880], 196
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26624], 232
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+26912], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26656], 232
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+26944], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26688], 232
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+26976], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26720], 232
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+27008], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26752], 232
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+27040], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26784], 232
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+27072], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26816], 232
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+27104], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26848], 232
vpaddq ymm7, ymm7, ymm30
mov eax, 11
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+26624], 232
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25344], 196
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25856], 196
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+81408]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+26656], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25376], 196
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25888], 196
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+81440]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+26688], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25408], 196
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25920], 196
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+81472]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+26720], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25440], 196
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25952], 196
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+81504]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+26752], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25472], 196
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25984], 196
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+81536]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+26784], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25504], 196
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26016], 196
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+81568]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+26816], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25536], 196
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26048], 196
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+81600]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+26848], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25568], 196
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26080], 196
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+81632]
call 54f
vmovdqu64 YMMWORD PTR [rdi+27392], ymm0
vmovdqu64 YMMWORD PTR [rdi+27424], ymm1
vmovdqu64 YMMWORD PTR [rdi+27456], ymm2
vmovdqu64 YMMWORD PTR [rdi+27488], ymm3
vmovdqu64 YMMWORD PTR [rdi+27520], ymm4
vmovdqu64 YMMWORD PTR [rdi+27552], ymm5
vmovdqu64 YMMWORD PTR [rdi+27584], ymm6
vmovdqu64 YMMWORD PTR [rdi+27616], ymm7
vpermq ymm0, YMMWORD PTR [rdi+26880], 132
vpermq ymm1, YMMWORD PTR [rdi+26912], 132
vpermq ymm2, YMMWORD PTR [rdi+26944], 132
vpermq ymm3, YMMWORD PTR [rdi+26976], 132
vpermq ymm4, YMMWORD PTR [rdi+27008], 132
vpermq ymm5, YMMWORD PTR [rdi+27040], 132
vpermq ymm6, YMMWORD PTR [rdi+27072], 132
vpermq ymm7, YMMWORD PTR [rdi+27104], 132
mov eax, 5
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+25856], 230
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26880], 164
vpaddq ymm8, ymm8, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25088], 230
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25344], 228
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83968]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+25888], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26912], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25120], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25376], 228
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84000]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+25920], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26944], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25152], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25408], 228
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84032]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+25952], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26976], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25184], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25440], 228
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84064]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+25984], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27008], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25216], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25472], 228
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84096]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+26016], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27040], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25248], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25504], 228
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84128]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+26048], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27072], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25280], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25536], 228
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84160]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+26080], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27104], 164
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25312], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25568], 228
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84192]
call 54f
vmovdqu64 YMMWORD PTR [rdi+27648], ymm0
vmovdqu64 YMMWORD PTR [rdi+27680], ymm1
vmovdqu64 YMMWORD PTR [rdi+27712], ymm2
vmovdqu64 YMMWORD PTR [rdi+27744], ymm3
vmovdqu64 YMMWORD PTR [rdi+27776], ymm4
vmovdqu64 YMMWORD PTR [rdi+27808], ymm5
vmovdqu64 YMMWORD PTR [rdi+27840], ymm6
vmovdqu64 YMMWORD PTR [rdi+27872], ymm7
mov eax, 9
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+26880], 39
mov eax, 6
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27136], 208
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+26912], 39
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27168], 208
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+26944], 39
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27200], 208
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+26976], 39
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27232], 208
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+27008], 39
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27264], 208
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+27040], 39
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27296], 208
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+27072], 39
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27328], 208
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+27104], 39
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27360], 208
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+27136], 208
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26880], 231
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26624], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+27168], 208
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26912], 231
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26656], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+27200], 208
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26944], 231
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26688], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+27232], 208
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26976], 231
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26720], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+27264], 208
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27008], 231
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26752], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+27296], 208
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27040], 231
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26784], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+27328], 208
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27072], 231
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26816], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+27360], 208
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27104], 231
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+26848], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+27904], ymm0
vmovdqu64 YMMWORD PTR [rdi+27936], ymm1
vmovdqu64 YMMWORD PTR [rdi+27968], ymm2
vmovdqu64 YMMWORD PTR [rdi+28000], ymm3
vmovdqu64 YMMWORD PTR [rdi+28032], ymm4
vmovdqu64 YMMWORD PTR [rdi+28064], ymm5
vmovdqu64 YMMWORD PTR [rdi+28096], ymm6
vmovdqu64 YMMWORD PTR [rdi+28128], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+26624], 229
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27392], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+26656], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27424], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+26688], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27456], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+26720], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27488], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+26752], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27520], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+26784], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27552], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+26816], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27584], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+26848], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27616], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+25856], 100
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27136], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25088], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27392], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25344], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27136], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27392], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84224]
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+25888], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27168], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25120], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27424], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25376], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27168], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27424], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84256]
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+25920], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27200], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25152], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27456], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25408], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27200], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27456], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84288]
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+25952], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27232], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25184], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27488], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25440], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27232], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27488], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84320]
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+25984], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27264], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25216], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27520], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25472], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27264], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27520], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84352]
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+26016], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27296], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25248], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27552], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25504], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27296], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27552], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84384]
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+26048], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27328], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25280], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27584], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25536], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27328], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27584], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84416]
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+26080], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27360], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25312], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27616], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25568], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27360], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+27616], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84448]
call 54f
vmovdqu64 YMMWORD PTR [rdi+28160], ymm0
vmovdqu64 YMMWORD PTR [rdi+28192], ymm1
vmovdqu64 YMMWORD PTR [rdi+28224], ymm2
vmovdqu64 YMMWORD PTR [rdi+28256], ymm3
vmovdqu64 YMMWORD PTR [rdi+28288], ymm4
vmovdqu64 YMMWORD PTR [rdi+28320], ymm5
vmovdqu64 YMMWORD PTR [rdi+28352], ymm6
vmovdqu64 YMMWORD PTR [rdi+28384], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+27392], 32
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26624], 231
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26880], 212
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+27424], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26656], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26912], 212
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+27456], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26688], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26944], 212
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+27488], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26720], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+26976], 212
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+27520], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26752], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27008], 212
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+27552], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26784], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27040], 212
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+27584], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26816], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27072], 212
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+27616], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26848], 231
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27104], 212
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+25856], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27392], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25088], 236
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27648], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25344], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 5
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+27648], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84224]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+25888], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27424], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25120], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27680], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25376], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+27680], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84256]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+25920], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27456], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25152], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27712], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25408], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+27712], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84288]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+25952], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27488], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25184], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27744], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25440], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+27744], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84320]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+25984], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27520], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25216], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27776], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25472], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+27776], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84352]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+26016], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27552], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25248], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27808], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25504], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+27808], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84384]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+26048], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27584], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25280], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27840], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25536], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+27840], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84416]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+26080], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27616], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25312], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27872], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25568], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+27872], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84448]
call 54f
vmovdqu64 YMMWORD PTR [rdi+28416], ymm0
vmovdqu64 YMMWORD PTR [rdi+28448], ymm1
vmovdqu64 YMMWORD PTR [rdi+28480], ymm2
vmovdqu64 YMMWORD PTR [rdi+28512], ymm3
vmovdqu64 YMMWORD PTR [rdi+28544], ymm4
vmovdqu64 YMMWORD PTR [rdi+28576], ymm5
vmovdqu64 YMMWORD PTR [rdi+28608], ymm6
vmovdqu64 YMMWORD PTR [rdi+28640], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+26880], 246
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27392], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+26912], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27424], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+26944], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27456], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+26976], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27488], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+27008], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27520], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+27040], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27552], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+27072], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27584], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+27104], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27616], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+25856], 100
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27648], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27904], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27136], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
mov eax, 2
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25088], 228
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27392], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25344], 100
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84480]
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+25888], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27680], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27936], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27168], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25120], 228
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27424], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25376], 100
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84512]
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+25920], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27712], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27968], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27200], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25152], 228
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27456], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25408], 100
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84544]
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+25952], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27744], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+28000], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27232], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25184], 228
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27488], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25440], 100
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84576]
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+25984], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27776], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+28032], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27264], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25216], 228
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27520], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25472], 100
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84608]
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+26016], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27808], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+28064], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27296], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25248], 228
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27552], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25504], 100
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84640]
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+26048], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27840], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+28096], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27328], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25280], 228
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27584], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25536], 100
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84672]
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+26080], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27872], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+28128], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27360], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+25312], 228
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27616], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+25568], 100
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84704]
call 54f
vmovdqu64 YMMWORD PTR [rdi+28672], ymm0
vmovdqu64 YMMWORD PTR [rdi+28704], ymm1
vmovdqu64 YMMWORD PTR [rdi+28736], ymm2
vmovdqu64 YMMWORD PTR [rdi+28768], ymm3
vmovdqu64 YMMWORD PTR [rdi+28800], ymm4
vmovdqu64 YMMWORD PTR [rdi+28832], ymm5
vmovdqu64 YMMWORD PTR [rdi+28864], ymm6
vmovdqu64 YMMWORD PTR [rdi+28896], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+27136], 212
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27392], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+27168], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27424], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+27200], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27456], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+27232], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27488], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+27264], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27520], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+27296], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27552], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+27328], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27584], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+27360], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27616], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+27904], 229
vpsllq ymm8, ymm8, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25856], 236
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+27648], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25088], 236
vpsubq ymm8, ymm8, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25344], 228
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84480]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+27936], 229
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25888], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+27680], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25120], 236
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25376], 228
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84512]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+27968], 229
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25920], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+27712], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25152], 236
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25408], 228
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84544]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+28000], 229
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25952], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+27744], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25184], 236
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25440], 228
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84576]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+28032], 229
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+25984], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+27776], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25216], 236
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25472], 228
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84608]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+28064], 229
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26016], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+27808], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25248], 236
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25504], 228
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84640]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+28096], 229
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26048], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+27840], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25280], 236
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25536], 228
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84672]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+28128], 229
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+26080], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+27872], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+25312], 236
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+25568], 228
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84704]
call 54f
vmovdqu64 YMMWORD PTR [rdi+28928], ymm0
vmovdqu64 YMMWORD PTR [rdi+28960], ymm1
vmovdqu64 YMMWORD PTR [rdi+28992], ymm2
vmovdqu64 YMMWORD PTR [rdi+29024], ymm3
vmovdqu64 YMMWORD PTR [rdi+29056], ymm4
vmovdqu64 YMMWORD PTR [rdi+29088], ymm5
vmovdqu64 YMMWORD PTR [rdi+29120], ymm6
vmovdqu64 YMMWORD PTR [rdi+29152], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+25600]
vmovdqu64 ymm1, YMMWORD PTR [rdi+25632]
vmovdqu64 ymm2, YMMWORD PTR [rdi+25664]
vmovdqu64 ymm3, YMMWORD PTR [rdi+25696]
vmovdqu64 ymm4, YMMWORD PTR [rdi+25728]
vmovdqu64 ymm5, YMMWORD PTR [rdi+25760]
vmovdqu64 ymm6, YMMWORD PTR [rdi+25792]
vmovdqu64 ymm7, YMMWORD PTR [rdi+25824]
mov eax, 5
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+26880], 196
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27904], 236
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+26912], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27936], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+26944], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27968], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+26976], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+28000], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+27008], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+28032], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+27040], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+28064], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+27072], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+28096], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+27104], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+28128], 236
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+29184], ymm0
vmovdqu64 YMMWORD PTR [rdi+29216], ymm1
vmovdqu64 YMMWORD PTR [rdi+29248], ymm2
vmovdqu64 YMMWORD PTR [rdi+29280], ymm3
vmovdqu64 YMMWORD PTR [rdi+29312], ymm4
vmovdqu64 YMMWORD PTR [rdi+29344], ymm5
vmovdqu64 YMMWORD PTR [rdi+29376], ymm6
vmovdqu64 YMMWORD PTR [rdi+29408], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28160], 160
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27136], 230
vpaddq ymm29, ymm29, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27392], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28160], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27136], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27392], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29440], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28192], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27168], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27424], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28192], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27168], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27424], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29472], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28224], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27200], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27456], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28224], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27200], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27456], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29504], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28256], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27232], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27488], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28256], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27232], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27488], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29536], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28288], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27264], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27520], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28288], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27264], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27520], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29568], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28320], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27296], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27552], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28320], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27296], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27552], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29600], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28352], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27328], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27584], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28352], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27328], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27584], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29632], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28384], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27360], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27616], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28384], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27360], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27616], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29664], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28416], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27392], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27648], 212
vpaddq ymm29, ymm29, ymm30
mov eax, 5
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27648], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28416], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29696], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28448], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27424], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27680], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27680], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28448], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29728], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28480], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27456], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27712], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27712], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28480], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29760], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28512], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27488], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27744], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27744], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28512], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29792], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28544], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27520], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27776], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27776], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28544], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29824], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28576], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27552], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27808], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27808], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28576], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29856], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28608], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27584], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27840], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27840], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28608], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29888], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28640], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27616], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27872], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27872], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28640], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29920], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28672], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28672], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27648], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27904], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27136], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27392], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29952], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28704], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28704], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27680], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27936], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27168], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27424], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+29984], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28736], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28736], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27712], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27968], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27200], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27456], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30016], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28768], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28768], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27744], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+28000], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27232], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27488], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30048], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28800], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28800], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27776], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+28032], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27264], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27520], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30080], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28832], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28832], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27808], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+28064], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27296], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27552], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30112], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28864], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28864], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27840], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+28096], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27328], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27584], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30144], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+28896], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28896], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27872], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+28128], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+27360], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+27616], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30176], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+27904], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28928], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28928], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27648], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30208], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+27936], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28960], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28960], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27680], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30240], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+27968], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28992], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+28992], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27712], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30272], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+28000], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29024], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29024], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27744], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30304], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+28032], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29056], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29056], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27776], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30336], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+28064], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29088], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29088], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27808], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30368], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+28096], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29120], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29120], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27840], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30400], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+28128], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29152], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29152], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+27872], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+30432], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+29184]
vmovdqu64 YMMWORD PTR [rdi+30464], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+29216]
vmovdqu64 YMMWORD PTR [rdi+30496], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+29248]
vmovdqu64 YMMWORD PTR [rdi+30528], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+29280]
vmovdqu64 YMMWORD PTR [rdi+30560], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+29312]
vmovdqu64 YMMWORD PTR [rdi+30592], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+29344]
vmovdqu64 YMMWORD PTR [rdi+30624], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+29376]
vmovdqu64 YMMWORD PTR [rdi+30656], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+29408]
vmovdqu64 YMMWORD PTR [rdi+30688], ymm29
mov eax, 13
kmovw k5, eax
vpermq ymm0{{k5}}{{z}}, YMMWORD PTR [rdi+29952], 230
mov eax, 14
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29440], 224
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30208], 230
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 224
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+84736]
vpermq ymm1{{k5}}{{z}}, YMMWORD PTR [rdi+29984], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29472], 224
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30240], 230
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 224
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+84768]
vpermq ymm2{{k5}}{{z}}, YMMWORD PTR [rdi+30016], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29504], 224
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30272], 230
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 224
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+84800]
vpermq ymm3{{k5}}{{z}}, YMMWORD PTR [rdi+30048], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29536], 224
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30304], 230
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 224
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+84832]
vpermq ymm4{{k5}}{{z}}, YMMWORD PTR [rdi+30080], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29568], 224
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30336], 230
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 224
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+84864]
vpermq ymm5{{k5}}{{z}}, YMMWORD PTR [rdi+30112], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29600], 224
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30368], 230
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 224
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+84896]
vpermq ymm6{{k5}}{{z}}, YMMWORD PTR [rdi+30144], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29632], 224
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30400], 230
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 224
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+84928]
vpermq ymm7{{k5}}{{z}}, YMMWORD PTR [rdi+30176], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29664], 224
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30432], 230
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 224
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+84960]
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+29952], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29440], 224
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29696], 230
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30208], 224
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+29984], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29472], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29728], 230
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30240], 224
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+30016], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29504], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29760], 230
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30272], 224
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+30048], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29536], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29792], 230
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30304], 224
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+30080], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29568], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29824], 230
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30336], 224
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+30112], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29600], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29856], 230
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30368], 224
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+30144], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29632], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29888], 230
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30400], 224
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+30176], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29664], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29920], 230
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30432], 224
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+30720], ymm0
vmovdqu64 YMMWORD PTR [rdi+30752], ymm1
vmovdqu64 YMMWORD PTR [rdi+30784], ymm2
vmovdqu64 YMMWORD PTR [rdi+30816], ymm3
vmovdqu64 YMMWORD PTR [rdi+30848], ymm4
vmovdqu64 YMMWORD PTR [rdi+30880], ymm5
vmovdqu64 YMMWORD PTR [rdi+30912], ymm6
vmovdqu64 YMMWORD PTR [rdi+30944], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+30720]
vmovdqu64 ymm1, YMMWORD PTR [rdi+30752]
vmovdqu64 ymm2, YMMWORD PTR [rdi+30784]
vmovdqu64 ymm3, YMMWORD PTR [rdi+30816]
vmovdqu64 ymm4, YMMWORD PTR [rdi+30848]
vmovdqu64 ymm5, YMMWORD PTR [rdi+30880]
vmovdqu64 ymm6, YMMWORD PTR [rdi+30912]
vmovdqu64 ymm7, YMMWORD PTR [rdi+30944]
mov eax, 13
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29952], 230
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 224
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29696], 232
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29984], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29728], 232
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+30016], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29760], 232
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+30048], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29792], 232
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+30080], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29824], 232
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+30112], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29856], 232
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+30144], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29888], 232
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+30176], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29920], 232
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+30976], ymm0
vmovdqu64 YMMWORD PTR [rdi+31008], ymm1
vmovdqu64 YMMWORD PTR [rdi+31040], ymm2
vmovdqu64 YMMWORD PTR [rdi+31072], ymm3
vmovdqu64 YMMWORD PTR [rdi+31104], ymm4
vmovdqu64 YMMWORD PTR [rdi+31136], ymm5
vmovdqu64 YMMWORD PTR [rdi+31168], ymm6
vmovdqu64 YMMWORD PTR [rdi+31200], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+30976]
vmovdqu64 ymm1, YMMWORD PTR [rdi+31008]
vmovdqu64 ymm2, YMMWORD PTR [rdi+31040]
vmovdqu64 ymm3, YMMWORD PTR [rdi+31072]
vmovdqu64 ymm4, YMMWORD PTR [rdi+31104]
vmovdqu64 ymm5, YMMWORD PTR [rdi+31136]
vmovdqu64 ymm6, YMMWORD PTR [rdi+31168]
vmovdqu64 ymm7, YMMWORD PTR [rdi+31200]
mov eax, 13
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29952], 230
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 224
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30208], 232
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29984], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30240], 232
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+30016], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30272], 232
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+30048], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30304], 232
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+30080], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30336], 232
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+30112], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30368], 232
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+30144], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30400], 232
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+30176], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30432], 232
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+31232], ymm0
vmovdqu64 YMMWORD PTR [rdi+31264], ymm1
vmovdqu64 YMMWORD PTR [rdi+31296], ymm2
vmovdqu64 YMMWORD PTR [rdi+31328], ymm3
vmovdqu64 YMMWORD PTR [rdi+31360], ymm4
vmovdqu64 YMMWORD PTR [rdi+31392], ymm5
vmovdqu64 YMMWORD PTR [rdi+31424], ymm6
vmovdqu64 YMMWORD PTR [rdi+31456], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+31232]
vmovdqu64 ymm1, YMMWORD PTR [rdi+31264]
vmovdqu64 ymm2, YMMWORD PTR [rdi+31296]
vmovdqu64 ymm3, YMMWORD PTR [rdi+31328]
vmovdqu64 ymm4, YMMWORD PTR [rdi+31360]
vmovdqu64 ymm5, YMMWORD PTR [rdi+31392]
vmovdqu64 ymm6, YMMWORD PTR [rdi+31424]
vmovdqu64 ymm7, YMMWORD PTR [rdi+31456]
mov eax, 13
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29440], 230
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 224
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30208], 230
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29696], 224
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29472], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30240], 230
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29728], 224
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+29504], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30272], 230
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29760], 224
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+29536], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30304], 230
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29792], 224
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+29568], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30336], 230
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29824], 224
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+29600], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30368], 230
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29856], 224
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+29632], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30400], 230
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29888], 224
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+29664], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30432], 230
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29920], 224
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+31488], ymm0
vmovdqu64 YMMWORD PTR [rdi+31520], ymm1
vmovdqu64 YMMWORD PTR [rdi+31552], ymm2
vmovdqu64 YMMWORD PTR [rdi+31584], ymm3
vmovdqu64 YMMWORD PTR [rdi+31616], ymm4
vmovdqu64 YMMWORD PTR [rdi+31648], ymm5
vmovdqu64 YMMWORD PTR [rdi+31680], ymm6
vmovdqu64 YMMWORD PTR [rdi+31712], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+31488]
vmovdqu64 ymm1, YMMWORD PTR [rdi+31520]
vmovdqu64 ymm2, YMMWORD PTR [rdi+31552]
vmovdqu64 ymm3, YMMWORD PTR [rdi+31584]
vmovdqu64 ymm4, YMMWORD PTR [rdi+31616]
vmovdqu64 ymm5, YMMWORD PTR [rdi+31648]
vmovdqu64 ymm6, YMMWORD PTR [rdi+31680]
vmovdqu64 ymm7, YMMWORD PTR [rdi+31712]
mov eax, 13
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29440], 230
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 224
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29696], 230
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30208], 224
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29472], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29728], 230
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30240], 224
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+29504], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29760], 230
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30272], 224
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+29536], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29792], 230
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30304], 224
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+29568], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29824], 230
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30336], 224
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+29600], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29856], 230
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30368], 224
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+29632], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29888], 230
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30400], 224
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+29664], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29920], 230
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30432], 224
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+31744], ymm0
vmovdqu64 YMMWORD PTR [rdi+31776], ymm1
vmovdqu64 YMMWORD PTR [rdi+31808], ymm2
vmovdqu64 YMMWORD PTR [rdi+31840], ymm3
vmovdqu64 YMMWORD PTR [rdi+31872], ymm4
vmovdqu64 YMMWORD PTR [rdi+31904], ymm5
vmovdqu64 YMMWORD PTR [rdi+31936], ymm6
vmovdqu64 YMMWORD PTR [rdi+31968], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+31744]
vmovdqu64 ymm1, YMMWORD PTR [rdi+31776]
vmovdqu64 ymm2, YMMWORD PTR [rdi+31808]
vmovdqu64 ymm3, YMMWORD PTR [rdi+31840]
vmovdqu64 ymm4, YMMWORD PTR [rdi+31872]
vmovdqu64 ymm5, YMMWORD PTR [rdi+31904]
vmovdqu64 ymm6, YMMWORD PTR [rdi+31936]
vmovdqu64 ymm7, YMMWORD PTR [rdi+31968]
mov eax, 13
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29440], 230
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 224
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29696], 232
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29472], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29728], 232
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+29504], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29760], 232
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+29536], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29792], 232
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+29568], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29824], 232
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+29600], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29856], 232
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+29632], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29888], 232
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+29664], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29920], 232
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+32000], ymm0
vmovdqu64 YMMWORD PTR [rdi+32032], ymm1
vmovdqu64 YMMWORD PTR [rdi+32064], ymm2
vmovdqu64 YMMWORD PTR [rdi+32096], ymm3
vmovdqu64 YMMWORD PTR [rdi+32128], ymm4
vmovdqu64 YMMWORD PTR [rdi+32160], ymm5
vmovdqu64 YMMWORD PTR [rdi+32192], ymm6
vmovdqu64 YMMWORD PTR [rdi+32224], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+32000]
vmovdqu64 ymm1, YMMWORD PTR [rdi+32032]
vmovdqu64 ymm2, YMMWORD PTR [rdi+32064]
vmovdqu64 ymm3, YMMWORD PTR [rdi+32096]
vmovdqu64 ymm4, YMMWORD PTR [rdi+32128]
vmovdqu64 ymm5, YMMWORD PTR [rdi+32160]
vmovdqu64 ymm6, YMMWORD PTR [rdi+32192]
vmovdqu64 ymm7, YMMWORD PTR [rdi+32224]
mov eax, 13
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29440], 230
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 224
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30208], 232
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29472], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 224
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30240], 232
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+29504], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 224
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30272], 232
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+29536], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 224
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30304], 232
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+29568], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 224
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30336], 232
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+29600], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 224
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30368], 232
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+29632], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 224
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30400], 232
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+29664], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 224
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30432], 232
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+32256], ymm0
vmovdqu64 YMMWORD PTR [rdi+32288], ymm1
vmovdqu64 YMMWORD PTR [rdi+32320], ymm2
vmovdqu64 YMMWORD PTR [rdi+32352], ymm3
vmovdqu64 YMMWORD PTR [rdi+32384], ymm4
vmovdqu64 YMMWORD PTR [rdi+32416], ymm5
vmovdqu64 YMMWORD PTR [rdi+32448], ymm6
vmovdqu64 YMMWORD PTR [rdi+32480], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+32256], 36
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32000], 196
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+32288], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32032], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+32320], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32064], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+32352], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32096], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+32384], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32128], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+32416], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32160], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+32448], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32192], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+32480], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32224], 196
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+29952], 228
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29440], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32256], 212
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+32000], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 230
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 224
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+29984], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29472], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32288], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+32032], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 230
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 224
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+30016], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29504], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32320], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+32064], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 230
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 224
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+30048], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29536], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32352], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+32096], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 230
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 224
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+30080], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29568], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32384], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+32128], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 230
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 224
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+30112], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29600], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32416], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+32160], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 230
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 224
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+30144], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29632], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32448], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+32192], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 230
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 224
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+30176], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29664], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32480], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+32224], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 230
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 224
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+32512], ymm0
vmovdqu64 YMMWORD PTR [rdi+32544], ymm1
vmovdqu64 YMMWORD PTR [rdi+32576], ymm2
vmovdqu64 YMMWORD PTR [rdi+32608], ymm3
vmovdqu64 YMMWORD PTR [rdi+32640], ymm4
vmovdqu64 YMMWORD PTR [rdi+32672], ymm5
vmovdqu64 YMMWORD PTR [rdi+32704], ymm6
vmovdqu64 YMMWORD PTR [rdi+32736], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+32512], 36
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31744], 196
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+32544], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31776], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+32576], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31808], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+32608], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31840], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+32640], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31872], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+32672], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31904], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+32704], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31936], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+32736], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31968], 196
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+29952], 228
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29440], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32512], 212
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31744], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29696], 230
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 224
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+29984], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29472], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32544], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31776], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29728], 230
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 224
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+30016], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29504], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32576], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31808], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29760], 230
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 224
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+30048], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29536], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32608], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31840], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29792], 230
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 224
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+30080], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29568], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32640], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31872], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29824], 230
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 224
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+30112], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29600], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32672], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31904], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29856], 230
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 224
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+30144], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29632], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32704], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31936], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29888], 230
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 224
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+30176], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29664], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32736], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31968], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29920], 230
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 224
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+32768], ymm0
vmovdqu64 YMMWORD PTR [rdi+32800], ymm1
vmovdqu64 YMMWORD PTR [rdi+32832], ymm2
vmovdqu64 YMMWORD PTR [rdi+32864], ymm3
vmovdqu64 YMMWORD PTR [rdi+32896], ymm4
vmovdqu64 YMMWORD PTR [rdi+32928], ymm5
vmovdqu64 YMMWORD PTR [rdi+32960], ymm6
vmovdqu64 YMMWORD PTR [rdi+32992], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+32768], 36
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31488], 196
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+32800], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31520], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+32832], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31552], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+32864], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31584], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+32896], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31616], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+32928], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31648], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+32960], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31680], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+32992], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31712], 196
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+29952], 228
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29440], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32768], 212
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31488], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 232
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+29984], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29472], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32800], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31520], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 232
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+30016], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29504], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32832], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31552], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 232
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+30048], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29536], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32864], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31584], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 232
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+30080], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29568], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32896], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31616], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 232
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+30112], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29600], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32928], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31648], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 232
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+30144], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29632], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32960], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31680], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 232
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+30176], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29664], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+32992], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31712], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 232
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+33024], ymm0
vmovdqu64 YMMWORD PTR [rdi+33056], ymm1
vmovdqu64 YMMWORD PTR [rdi+33088], ymm2
vmovdqu64 YMMWORD PTR [rdi+33120], ymm3
vmovdqu64 YMMWORD PTR [rdi+33152], ymm4
vmovdqu64 YMMWORD PTR [rdi+33184], ymm5
vmovdqu64 YMMWORD PTR [rdi+33216], ymm6
vmovdqu64 YMMWORD PTR [rdi+33248], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+33024], 36
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31232], 196
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+33056], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31264], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+33088], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31296], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+33120], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31328], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+33152], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31360], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+33184], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31392], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+33216], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31424], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+33248], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31456], 196
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+29952], 228
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29440], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33024], 212
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31232], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 232
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+29984], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29472], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33056], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31264], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 232
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+30016], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29504], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33088], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31296], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 232
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+30048], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29536], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33120], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31328], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 232
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+30080], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29568], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33152], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31360], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 232
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+30112], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29600], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33184], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31392], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 232
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+30144], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29632], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33216], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31424], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 232
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+30176], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29664], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33248], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31456], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 232
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+33280], ymm0
vmovdqu64 YMMWORD PTR [rdi+33312], ymm1
vmovdqu64 YMMWORD PTR [rdi+33344], ymm2
vmovdqu64 YMMWORD PTR [rdi+33376], ymm3
vmovdqu64 YMMWORD PTR [rdi+33408], ymm4
vmovdqu64 YMMWORD PTR [rdi+33440], ymm5
vmovdqu64 YMMWORD PTR [rdi+33472], ymm6
vmovdqu64 YMMWORD PTR [rdi+33504], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+33280], 36
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30976], 196
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+33312], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31008], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+33344], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31040], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+33376], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31072], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+33408], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31104], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+33440], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31136], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+33472], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31168], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+33504], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+31200], 196
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+29440], 228
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29952], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33280], 212
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30976], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 230
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 224
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+29472], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29984], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33312], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31008], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 230
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 224
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+29504], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30016], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33344], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31040], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 230
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 224
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+29536], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30048], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33376], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31072], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 230
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 224
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+29568], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30080], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33408], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31104], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 230
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 224
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+29600], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30112], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33440], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31136], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 230
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 224
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+29632], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30144], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33472], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31168], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 230
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 224
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+29664], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30176], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33504], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+31200], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 230
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 224
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+33536], ymm0
vmovdqu64 YMMWORD PTR [rdi+33568], ymm1
vmovdqu64 YMMWORD PTR [rdi+33600], ymm2
vmovdqu64 YMMWORD PTR [rdi+33632], ymm3
vmovdqu64 YMMWORD PTR [rdi+33664], ymm4
vmovdqu64 YMMWORD PTR [rdi+33696], ymm5
vmovdqu64 YMMWORD PTR [rdi+33728], ymm6
vmovdqu64 YMMWORD PTR [rdi+33760], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+33536], 36
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30720], 196
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+33568], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30752], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+33600], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30784], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+33632], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30816], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+33664], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30848], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+33696], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30880], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+33728], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30912], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+33760], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30944], 196
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+29440], 228
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29952], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33536], 212
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30720], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29696], 230
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 224
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84736]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+29472], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29984], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33568], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30752], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29728], 230
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 224
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84768]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+29504], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30016], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33600], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30784], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29760], 230
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 224
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84800]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+29536], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30048], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33632], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30816], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29792], 230
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 224
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84832]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+29568], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30080], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33664], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30848], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29824], 230
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 224
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84864]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+29600], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30112], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33696], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30880], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29856], 230
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 224
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84896]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+29632], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30144], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33728], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30912], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29888], 230
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 224
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84928]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+29664], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30176], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33760], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30944], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29920], 230
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 224
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84960]
call 54f
vmovdqu64 YMMWORD PTR [rdi+33792], ymm0
vmovdqu64 YMMWORD PTR [rdi+33824], ymm1
vmovdqu64 YMMWORD PTR [rdi+33856], ymm2
vmovdqu64 YMMWORD PTR [rdi+33888], ymm3
vmovdqu64 YMMWORD PTR [rdi+33920], ymm4
vmovdqu64 YMMWORD PTR [rdi+33952], ymm5
vmovdqu64 YMMWORD PTR [rdi+33984], ymm6
vmovdqu64 YMMWORD PTR [rdi+34016], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+33792], 36
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+81408]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+33824], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+81440]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+33856], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+81472]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+33888], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+81504]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+33920], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+81536]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+33952], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+81568]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+33984], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+81600]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34016], 36
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+81632]
mov eax, 9
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+29440], 36
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29952], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33792], 212
vpaddq ymm8, ymm8, ymm30
mov eax, 10
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29696], 40
vpsubq ymm8, ymm8, ymm30
mov eax, 1
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84992]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+29472], 36
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29984], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33824], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29728], 40
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+85024]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+29504], 36
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30016], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33856], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29760], 40
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+85056]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+29536], 36
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30048], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33888], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29792], 40
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+85088]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+29568], 36
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30080], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33920], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29824], 40
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+85120]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+29600], 36
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30112], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33952], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29856], 40
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+85152]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+29632], 36
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30144], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+33984], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29888], 40
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+85184]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+29664], 36
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30176], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34016], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29920], 40
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+85216]
call 54f
vmovdqu64 YMMWORD PTR [rdi+34048], ymm0
vmovdqu64 YMMWORD PTR [rdi+34080], ymm1
vmovdqu64 YMMWORD PTR [rdi+34112], ymm2
vmovdqu64 YMMWORD PTR [rdi+34144], ymm3
vmovdqu64 YMMWORD PTR [rdi+34176], ymm4
vmovdqu64 YMMWORD PTR [rdi+34208], ymm5
vmovdqu64 YMMWORD PTR [rdi+34240], ymm6
vmovdqu64 YMMWORD PTR [rdi+34272], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+30208], 108
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34048], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29696], 244
vpaddq ymm0, ymm0, ymm30
mov eax, 14
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29952], 252
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+82688]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+30240], 108
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34080], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29728], 244
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29984], 252
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+82720]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+30272], 108
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34112], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29760], 244
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30016], 252
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+82752]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+30304], 108
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34144], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29792], 244
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30048], 252
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+82784]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+30336], 108
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34176], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29824], 244
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30080], 252
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+82816]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+30368], 108
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34208], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29856], 244
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30112], 252
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+82848]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+30400], 108
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34240], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29888], 244
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30144], 252
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+82880]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+30432], 108
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34272], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29920], 244
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30176], 252
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+82912]
mov eax, 6
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+34048], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33792], 164
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+85248]
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+34080], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33824], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+85280]
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+34112], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33856], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+85312]
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+34144], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33888], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+85344]
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+34176], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33920], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+85376]
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+34208], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33952], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+85408]
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+34240], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33984], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+85440]
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+34272], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+34016], 164
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+85472]
call 54f
vmovdqu64 YMMWORD PTR [rdi+34304], ymm0
vmovdqu64 YMMWORD PTR [rdi+34336], ymm1
vmovdqu64 YMMWORD PTR [rdi+34368], ymm2
vmovdqu64 YMMWORD PTR [rdi+34400], ymm3
vmovdqu64 YMMWORD PTR [rdi+34432], ymm4
vmovdqu64 YMMWORD PTR [rdi+34464], ymm5
vmovdqu64 YMMWORD PTR [rdi+34496], ymm6
vmovdqu64 YMMWORD PTR [rdi+34528], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+29696], 228
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34304], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 244
vpaddq ymm0, ymm0, ymm30
mov eax, 12
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29440], 244
vpsubq ymm0, ymm0, ymm30
mov eax, 2
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29952], 236
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+85504]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34336], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 244
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29472], 244
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29984], 236
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+85536]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34368], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 244
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29504], 244
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30016], 236
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+85568]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34400], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 244
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29536], 244
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30048], 236
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+85600]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34432], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 244
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29568], 244
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30080], 236
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+85632]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34464], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 244
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29600], 244
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30112], 236
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+85664]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34496], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 244
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29632], 244
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30144], 236
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+85696]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34528], 228
vpsllq ymm30, ymm30, 1
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 244
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29664], 244
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30176], 236
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+85728]
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+34304], 228
vpsllq ymm8, ymm8, 1
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+33536], 232
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33280], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33024], 164
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+34336], 228
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+33568], 232
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33312], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33056], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+34368], 228
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+33600], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33344], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33088], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+34400], 228
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+33632], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33376], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33120], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+34432], 228
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+33664], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33408], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33152], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+34464], 228
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+33696], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33440], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33184], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+34496], 228
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+33728], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33472], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33216], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+34528], 228
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+33760], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33504], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33248], 164
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+34560], ymm0
vmovdqu64 YMMWORD PTR [rdi+34592], ymm1
vmovdqu64 YMMWORD PTR [rdi+34624], ymm2
vmovdqu64 YMMWORD PTR [rdi+34656], ymm3
vmovdqu64 YMMWORD PTR [rdi+34688], ymm4
vmovdqu64 YMMWORD PTR [rdi+34720], ymm5
vmovdqu64 YMMWORD PTR [rdi+34752], ymm6
vmovdqu64 YMMWORD PTR [rdi+34784], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+30208], 245
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 3
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29440], 239
vpsubq ymm0, ymm0, ymm30
mov eax, 12
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29952], 84
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+85760]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+30240], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29472], 239
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29984], 84
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+85792]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+30272], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29504], 239
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30016], 84
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+85824]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+30304], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29536], 239
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30048], 84
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+85856]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+30336], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29568], 239
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30080], 84
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+85888]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+30368], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29600], 239
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30112], 84
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+85920]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+30400], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29632], 239
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30144], 84
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+85952]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+30432], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29664], 239
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30176], 84
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+85984]
mov eax, 9
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+32768], 230
mov eax, 6
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32512], 248
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+32800], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32544], 248
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+32832], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32576], 248
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+32864], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32608], 248
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+32896], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32640], 248
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+32928], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32672], 248
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+32960], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32704], 248
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+32992], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32736], 248
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+34816], ymm0
vmovdqu64 YMMWORD PTR [rdi+34848], ymm1
vmovdqu64 YMMWORD PTR [rdi+34880], ymm2
vmovdqu64 YMMWORD PTR [rdi+34912], ymm3
vmovdqu64 YMMWORD PTR [rdi+34944], ymm4
vmovdqu64 YMMWORD PTR [rdi+34976], ymm5
vmovdqu64 YMMWORD PTR [rdi+35008], ymm6
vmovdqu64 YMMWORD PTR [rdi+35040], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+30208], 245
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 3
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29952], 229
vpsubq ymm0, ymm0, ymm30
mov eax, 12
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29440], 84
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+86016]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+30240], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29984], 229
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29472], 84
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+86048]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+30272], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30016], 229
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29504], 84
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+86080]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+30304], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30048], 229
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29536], 84
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+86112]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+30336], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30080], 229
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29568], 84
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+86144]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+30368], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30112], 229
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29600], 84
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+86176]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+30400], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30144], 229
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29632], 84
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+86208]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+30432], 245
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30176], 229
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29664], 84
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+86240]
mov eax, 1
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+33024], 231
mov eax, 2
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33280], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k7, eax
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+33536], 244
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k1, eax
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33792], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 1
kmovw k2, eax
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+33056], 231
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33312], 236
vpaddq ymm9, ymm9, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33568], 244
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33824], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+33088], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33344], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33600], 244
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33856], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+33120], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33376], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33632], 244
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33888], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+33152], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33408], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33664], 244
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33920], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+33184], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33440], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33696], 244
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33952], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+33216], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33472], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33728], 244
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33984], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+33248], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33504], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33760], 244
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+34016], 228
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+35072], ymm0
vmovdqu64 YMMWORD PTR [rdi+35104], ymm1
vmovdqu64 YMMWORD PTR [rdi+35136], ymm2
vmovdqu64 YMMWORD PTR [rdi+35168], ymm3
vmovdqu64 YMMWORD PTR [rdi+35200], ymm4
vmovdqu64 YMMWORD PTR [rdi+35232], ymm5
vmovdqu64 YMMWORD PTR [rdi+35264], ymm6
vmovdqu64 YMMWORD PTR [rdi+35296], ymm7
mov eax, 1
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+30208], 229
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 3
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29440], 229
vpsubq ymm0, ymm0, ymm30
mov eax, 12
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29952], 244
vpsubq ymm0, ymm0, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30208], 244
vpsubq ymm0, ymm0, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+86272]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+30240], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29472], 229
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29984], 244
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30240], 244
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+86304]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+30272], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29504], 229
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30016], 244
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30272], 244
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+86336]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+30304], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29536], 229
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30048], 244
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30304], 244
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+86368]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+30336], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29568], 229
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30080], 244
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30336], 244
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+86400]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+30368], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29600], 229
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30112], 244
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30368], 244
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+86432]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+30400], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29632], 229
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30144], 244
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30400], 244
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+86464]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+30432], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29664], 229
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30176], 244
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+30432], 244
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+86496]
vpermq ymm8, YMMWORD PTR [rdi+34048], 147
vpermq ymm9, YMMWORD PTR [rdi+34080], 147
vpermq ymm10, YMMWORD PTR [rdi+34112], 147
vpermq ymm11, YMMWORD PTR [rdi+34144], 147
vpermq ymm12, YMMWORD PTR [rdi+34176], 147
vpermq ymm13, YMMWORD PTR [rdi+34208], 147
vpermq ymm14, YMMWORD PTR [rdi+34240], 147
vpermq ymm15, YMMWORD PTR [rdi+34272], 147
call 54f
vmovdqu64 YMMWORD PTR [rdi+35328], ymm0
vmovdqu64 YMMWORD PTR [rdi+35360], ymm1
vmovdqu64 YMMWORD PTR [rdi+35392], ymm2
vmovdqu64 YMMWORD PTR [rdi+35424], ymm3
vmovdqu64 YMMWORD PTR [rdi+35456], ymm4
vmovdqu64 YMMWORD PTR [rdi+35488], ymm5
vmovdqu64 YMMWORD PTR [rdi+35520], ymm6
vmovdqu64 YMMWORD PTR [rdi+35552], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29952], 239
vpxorq ymm0, ymm0, ymm0
vpsubq ymm0, ymm0, ymm30
mov eax, 5
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30208], 245
vpsubq ymm0, ymm0, ymm30
mov eax, 10
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpsubq ymm0, ymm0, ymm30
mov eax, 12
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29440], 244
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+86528]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29984], 239
vpxorq ymm1, ymm1, ymm1
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30240], 245
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29472], 244
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+86560]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30016], 239
vpxorq ymm2, ymm2, ymm2
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30272], 245
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29504], 244
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+86592]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30048], 239
vpxorq ymm3, ymm3, ymm3
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30304], 245
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29536], 244
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+86624]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30080], 239
vpxorq ymm4, ymm4, ymm4
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30336], 245
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29568], 244
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+86656]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30112], 239
vpxorq ymm5, ymm5, ymm5
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30368], 245
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29600], 244
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+86688]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30144], 239
vpxorq ymm6, ymm6, ymm6
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30400], 245
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29632], 244
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+86720]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30176], 239
vpxorq ymm7, ymm7, ymm7
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30432], 245
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29664], 244
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+86752]
mov eax, 1
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+33792], 230
mov eax, 2
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33536], 232
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k7, eax
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+33280], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k1, eax
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33024], 164
vpaddq ymm8, ymm8, ymm30
mov eax, 1
kmovw k2, eax
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+33824], 230
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33568], 232
vpaddq ymm9, ymm9, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33312], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33056], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+33856], 230
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33600], 232
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33344], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33088], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+33888], 230
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33632], 232
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33376], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33120], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+33920], 230
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33664], 232
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33408], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33152], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+33952], 230
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33696], 232
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33440], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33184], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+33984], 230
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33728], 232
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33472], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33216], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+34016], 230
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33760], 232
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33504], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33248], 164
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+35584], ymm0
vmovdqu64 YMMWORD PTR [rdi+35616], ymm1
vmovdqu64 YMMWORD PTR [rdi+35648], ymm2
vmovdqu64 YMMWORD PTR [rdi+35680], ymm3
vmovdqu64 YMMWORD PTR [rdi+35712], ymm4
vmovdqu64 YMMWORD PTR [rdi+35744], ymm5
vmovdqu64 YMMWORD PTR [rdi+35776], ymm6
vmovdqu64 YMMWORD PTR [rdi+35808], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29440], 239
vpxorq ymm0, ymm0, ymm0
vpsubq ymm0, ymm0, ymm30
mov eax, 5
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30208], 245
vpsubq ymm0, ymm0, ymm30
mov eax, 10
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpsubq ymm0, ymm0, ymm30
mov eax, 12
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29952], 84
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+86784]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29472], 239
vpxorq ymm1, ymm1, ymm1
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30240], 245
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29984], 84
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+86816]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29504], 239
vpxorq ymm2, ymm2, ymm2
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30272], 245
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30016], 84
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+86848]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29536], 239
vpxorq ymm3, ymm3, ymm3
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30304], 245
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30048], 84
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+86880]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29568], 239
vpxorq ymm4, ymm4, ymm4
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30336], 245
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30080], 84
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+86912]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29600], 239
vpxorq ymm5, ymm5, ymm5
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30368], 245
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30112], 84
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+86944]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29632], 239
vpxorq ymm6, ymm6, ymm6
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30400], 245
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30144], 84
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+86976]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29664], 239
vpxorq ymm7, ymm7, ymm7
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30432], 245
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30176], 84
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+87008]
mov eax, 9
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+32768], 230
mov eax, 6
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32512], 248
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+32800], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32544], 248
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+32832], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32576], 248
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+32864], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32608], 248
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+32896], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32640], 248
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+32928], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32672], 248
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+32960], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32704], 248
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+32992], 230
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+32736], 248
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+35840], ymm0
vmovdqu64 YMMWORD PTR [rdi+35872], ymm1
vmovdqu64 YMMWORD PTR [rdi+35904], ymm2
vmovdqu64 YMMWORD PTR [rdi+35936], ymm3
vmovdqu64 YMMWORD PTR [rdi+35968], ymm4
vmovdqu64 YMMWORD PTR [rdi+36000], ymm5
vmovdqu64 YMMWORD PTR [rdi+36032], ymm6
vmovdqu64 YMMWORD PTR [rdi+36064], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29952], 229
vpxorq ymm0, ymm0, ymm0
vpsubq ymm0, ymm0, ymm30
mov eax, 5
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30208], 245
vpsubq ymm0, ymm0, ymm30
mov eax, 10
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpsubq ymm0, ymm0, ymm30
mov eax, 12
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29440], 84
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+86528]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+29984], 229
vpxorq ymm1, ymm1, ymm1
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30240], 245
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29472], 84
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+86560]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30016], 229
vpxorq ymm2, ymm2, ymm2
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30272], 245
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29504], 84
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+86592]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30048], 229
vpxorq ymm3, ymm3, ymm3
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30304], 245
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29536], 84
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+86624]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30080], 229
vpxorq ymm4, ymm4, ymm4
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30336], 245
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29568], 84
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+86656]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30112], 229
vpxorq ymm5, ymm5, ymm5
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30368], 245
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29600], 84
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+86688]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30144], 229
vpxorq ymm6, ymm6, ymm6
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30400], 245
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29632], 84
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+86720]
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+30176], 229
vpxorq ymm7, ymm7, ymm7
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30432], 245
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29664], 84
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+86752]
mov eax, 1
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+33024], 231
mov eax, 2
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+33280], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k7, eax
vpermq ymm30{{k7}}{{z}}, YMMWORD PTR [rdi+33536], 244
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k1, eax
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33792], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 1
kmovw k2, eax
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+33056], 231
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33312], 236
vpaddq ymm9, ymm9, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33568], 244
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33824], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+33088], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33344], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33600], 244
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33856], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+33120], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33376], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33632], 244
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33888], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+33152], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33408], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33664], 244
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33920], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+33184], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33440], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33696], 244
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33952], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+33216], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33472], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33728], 244
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+33984], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+33248], 231
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+33504], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+33760], 244
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+34016], 228
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+36096], ymm0
vmovdqu64 YMMWORD PTR [rdi+36128], ymm1
vmovdqu64 YMMWORD PTR [rdi+36160], ymm2
vmovdqu64 YMMWORD PTR [rdi+36192], ymm3
vmovdqu64 YMMWORD PTR [rdi+36224], ymm4
vmovdqu64 YMMWORD PTR [rdi+36256], ymm5
vmovdqu64 YMMWORD PTR [rdi+36288], ymm6
vmovdqu64 YMMWORD PTR [rdi+36320], ymm7
mov eax, 4
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34304], 212
mov eax, 8
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34560], 36
vpaddq ymm0, ymm0, ymm30
mov eax, 3
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29440], 229
vpsubq ymm0, ymm0, ymm30
mov eax, 1
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 229
vpsubq ymm0, ymm0, ymm30
mov eax, 2
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+87040]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34336], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34592], 36
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29472], 229
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 229
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+87072]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34368], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34624], 36
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29504], 229
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 229
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+87104]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34400], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34656], 36
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29536], 229
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 229
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+87136]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34432], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34688], 36
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29568], 229
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 229
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+87168]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34464], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34720], 36
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29600], 229
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 229
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+87200]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+34496], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34752], 36
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29632], 229
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 229
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+87232]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34528], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34784], 36
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+29664], 229
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 229
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+87264]
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+34048], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+34304], 212
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 164
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30208], 164
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83712]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+34080], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+34336], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30240], 164
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+83744]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+34112], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+34368], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30272], 164
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+83776]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+34144], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+34400], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30304], 164
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+83808]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+34176], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+34432], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30336], 164
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+83840]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+34208], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+34464], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30368], 164
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+83872]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+34240], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+34496], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30400], 164
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+83904]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+34272], 227
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+34528], 212
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 164
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30432], 164
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+83936]
call 54f
vmovdqu64 YMMWORD PTR [rdi+36352], ymm0
vmovdqu64 YMMWORD PTR [rdi+36384], ymm1
vmovdqu64 YMMWORD PTR [rdi+36416], ymm2
vmovdqu64 YMMWORD PTR [rdi+36448], ymm3
vmovdqu64 YMMWORD PTR [rdi+36480], ymm4
vmovdqu64 YMMWORD PTR [rdi+36512], ymm5
vmovdqu64 YMMWORD PTR [rdi+36544], ymm6
vmovdqu64 YMMWORD PTR [rdi+36576], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34560], 196
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34304], 232
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34592], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34336], 232
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34624], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34368], 232
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34656], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34400], 232
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34688], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34432], 232
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34720], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34464], 232
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+34752], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34496], 232
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34784], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34528], 232
vpaddq ymm7, ymm7, ymm30
mov eax, 11
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+34304], 232
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29952], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+81408]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+34336], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29984], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+81440]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+34368], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30016], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+81472]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+34400], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30048], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+81504]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+34432], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30080], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+81536]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+34464], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30112], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+81568]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+34496], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30144], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+81600]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+34528], 232
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30176], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+81632]
call 54f
vmovdqu64 YMMWORD PTR [rdi+36608], ymm0
vmovdqu64 YMMWORD PTR [rdi+36640], ymm1
vmovdqu64 YMMWORD PTR [rdi+36672], ymm2
vmovdqu64 YMMWORD PTR [rdi+36704], ymm3
vmovdqu64 YMMWORD PTR [rdi+36736], ymm4
vmovdqu64 YMMWORD PTR [rdi+36768], ymm5
vmovdqu64 YMMWORD PTR [rdi+36800], ymm6
vmovdqu64 YMMWORD PTR [rdi+36832], ymm7
vpermq ymm0, YMMWORD PTR [rdi+34560], 132
vpermq ymm1, YMMWORD PTR [rdi+34592], 132
vpermq ymm2, YMMWORD PTR [rdi+34624], 132
vpermq ymm3, YMMWORD PTR [rdi+34656], 132
vpermq ymm4, YMMWORD PTR [rdi+34688], 132
vpermq ymm5, YMMWORD PTR [rdi+34720], 132
vpermq ymm6, YMMWORD PTR [rdi+34752], 132
vpermq ymm7, YMMWORD PTR [rdi+34784], 132
mov eax, 5
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29952], 230
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34560], 164
vpaddq ymm8, ymm8, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 196
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83968]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29984], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34592], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 196
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84000]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+30016], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34624], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 196
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84032]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+30048], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34656], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 196
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84064]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+30080], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34688], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 196
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84096]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+30112], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34720], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 196
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84128]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+30144], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34752], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 196
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84160]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+30176], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34784], 164
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 196
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84192]
call 54f
vmovdqu64 YMMWORD PTR [rdi+36864], ymm0
vmovdqu64 YMMWORD PTR [rdi+36896], ymm1
vmovdqu64 YMMWORD PTR [rdi+36928], ymm2
vmovdqu64 YMMWORD PTR [rdi+36960], ymm3
vmovdqu64 YMMWORD PTR [rdi+36992], ymm4
vmovdqu64 YMMWORD PTR [rdi+37024], ymm5
vmovdqu64 YMMWORD PTR [rdi+37056], ymm6
vmovdqu64 YMMWORD PTR [rdi+37088], ymm7
mov eax, 7
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34560], 204
mov eax, 8
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34816], 36
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34592], 204
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34848], 36
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34624], 204
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34880], 36
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34656], 204
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34912], 36
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34688], 204
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34944], 36
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34720], 204
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34976], 36
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+34752], 204
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35008], 36
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34784], 204
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35040], 36
vpaddq ymm7, ymm7, ymm30
mov eax, 5
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+29440], 230
mov eax, 1
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 230
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+34560], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34816], 36
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83968]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+29472], 230
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+34592], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34848], 36
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84000]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+29504], 230
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+34624], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34880], 36
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84032]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+29536], 230
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+34656], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34912], 36
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84064]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+29568], 230
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+34688], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34944], 36
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84096]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+29600], 230
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+34720], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34976], 36
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84128]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+29632], 230
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+34752], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35008], 36
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84160]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+29664], 230
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+34784], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35040], 36
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84192]
call 54f
vmovdqu64 YMMWORD PTR [rdi+37120], ymm0
vmovdqu64 YMMWORD PTR [rdi+37152], ymm1
vmovdqu64 YMMWORD PTR [rdi+37184], ymm2
vmovdqu64 YMMWORD PTR [rdi+37216], ymm3
vmovdqu64 YMMWORD PTR [rdi+37248], ymm4
vmovdqu64 YMMWORD PTR [rdi+37280], ymm5
vmovdqu64 YMMWORD PTR [rdi+37312], ymm6
vmovdqu64 YMMWORD PTR [rdi+37344], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34560], 196
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34816], 164
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34592], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34848], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34624], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34880], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34656], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34912], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34688], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34944], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34720], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34976], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+34752], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35008], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34784], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35040], 164
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29440], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34816], 164
vpaddq ymm8, ymm8, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 196
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83968]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29472], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34848], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 196
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84000]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+29504], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34880], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 196
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84032]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+29536], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34912], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 196
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84064]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+29568], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34944], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 196
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84096]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+29600], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34976], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 196
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84128]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+29632], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35008], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 196
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84160]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+29664], 230
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35040], 164
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 196
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84192]
call 54f
vmovdqu64 YMMWORD PTR [rdi+37376], ymm0
vmovdqu64 YMMWORD PTR [rdi+37408], ymm1
vmovdqu64 YMMWORD PTR [rdi+37440], ymm2
vmovdqu64 YMMWORD PTR [rdi+37472], ymm3
vmovdqu64 YMMWORD PTR [rdi+37504], ymm4
vmovdqu64 YMMWORD PTR [rdi+37536], ymm5
vmovdqu64 YMMWORD PTR [rdi+37568], ymm6
vmovdqu64 YMMWORD PTR [rdi+37600], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34560], 196
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34816], 236
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35072], 36
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34592], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34848], 236
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35104], 36
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34624], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34880], 236
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35136], 36
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34656], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34912], 236
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35168], 36
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34688], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34944], 236
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35200], 36
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34720], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34976], 236
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35232], 36
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+34752], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35008], 236
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35264], 36
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34784], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35040], 236
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35296], 36
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29952], 196
mov eax, 1
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 230
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34816], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35072], 36
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83968]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29984], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34848], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35104], 36
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84000]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+30016], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34880], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35136], 36
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84032]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+30048], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34912], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35168], 36
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84064]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+30080], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34944], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35200], 36
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84096]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+30112], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34976], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35232], 36
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84128]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+30144], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35008], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35264], 36
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84160]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+30176], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35040], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35296], 36
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84192]
call 54f
vmovdqu64 YMMWORD PTR [rdi+37632], ymm0
vmovdqu64 YMMWORD PTR [rdi+37664], ymm1
vmovdqu64 YMMWORD PTR [rdi+37696], ymm2
vmovdqu64 YMMWORD PTR [rdi+37728], ymm3
vmovdqu64 YMMWORD PTR [rdi+37760], ymm4
vmovdqu64 YMMWORD PTR [rdi+37792], ymm5
vmovdqu64 YMMWORD PTR [rdi+37824], ymm6
vmovdqu64 YMMWORD PTR [rdi+37856], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34560], 196
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35072], 164
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34592], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35104], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34624], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35136], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34656], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35168], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34688], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35200], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34720], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35232], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+34752], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35264], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34784], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35296], 164
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29952], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35072], 164
vpaddq ymm8, ymm8, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 196
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83968]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29984], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35104], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 196
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84000]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+30016], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35136], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 196
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84032]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+30048], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35168], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 196
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84064]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+30080], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35200], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 196
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84096]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+30112], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35232], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 196
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84128]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+30144], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35264], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 196
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84160]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+30176], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35296], 164
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 196
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84192]
call 54f
vmovdqu64 YMMWORD PTR [rdi+37888], ymm0
vmovdqu64 YMMWORD PTR [rdi+37920], ymm1
vmovdqu64 YMMWORD PTR [rdi+37952], ymm2
vmovdqu64 YMMWORD PTR [rdi+37984], ymm3
vmovdqu64 YMMWORD PTR [rdi+38016], ymm4
vmovdqu64 YMMWORD PTR [rdi+38048], ymm5
vmovdqu64 YMMWORD PTR [rdi+38080], ymm6
vmovdqu64 YMMWORD PTR [rdi+38112], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34560], 196
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35072], 236
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35328], 36
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34592], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35104], 236
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35360], 36
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34624], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35136], 236
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35392], 36
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34656], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35168], 236
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35424], 36
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34688], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35200], 236
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35456], 36
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34720], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35232], 236
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35488], 36
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+34752], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35264], 236
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35520], 36
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34784], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35296], 236
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35552], 36
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29440], 196
mov eax, 1
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 230
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35072], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35328], 36
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83968]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29472], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35104], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35360], 36
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84000]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+29504], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35136], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35392], 36
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84032]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+29536], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35168], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35424], 36
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84064]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+29568], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35200], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35456], 36
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84096]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+29600], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35232], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35488], 36
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84128]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+29632], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35264], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35520], 36
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84160]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+29664], 196
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35296], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+35552], 36
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84192]
call 54f
vmovdqu64 YMMWORD PTR [rdi+38144], ymm0
vmovdqu64 YMMWORD PTR [rdi+38176], ymm1
vmovdqu64 YMMWORD PTR [rdi+38208], ymm2
vmovdqu64 YMMWORD PTR [rdi+38240], ymm3
vmovdqu64 YMMWORD PTR [rdi+38272], ymm4
vmovdqu64 YMMWORD PTR [rdi+38304], ymm5
vmovdqu64 YMMWORD PTR [rdi+38336], ymm6
vmovdqu64 YMMWORD PTR [rdi+38368], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34560], 196
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35328], 164
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34592], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35360], 164
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34624], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35392], 164
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34656], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35424], 164
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34688], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35456], 164
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34720], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35488], 164
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+34752], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35520], 164
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34784], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35552], 164
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29440], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35328], 164
vpaddq ymm8, ymm8, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 196
vpaddq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83968]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29472], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35360], 164
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 196
vpaddq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84000]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+29504], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35392], 164
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 196
vpaddq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84032]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+29536], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35424], 164
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 196
vpaddq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84064]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+29568], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35456], 164
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 196
vpaddq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84096]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+29600], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35488], 164
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 196
vpaddq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84128]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+29632], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35520], 164
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 196
vpaddq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84160]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+29664], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35552], 164
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 196
vpaddq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84192]
call 54f
vmovdqu64 YMMWORD PTR [rdi+38400], ymm0
vmovdqu64 YMMWORD PTR [rdi+38432], ymm1
vmovdqu64 YMMWORD PTR [rdi+38464], ymm2
vmovdqu64 YMMWORD PTR [rdi+38496], ymm3
vmovdqu64 YMMWORD PTR [rdi+38528], ymm4
vmovdqu64 YMMWORD PTR [rdi+38560], ymm5
vmovdqu64 YMMWORD PTR [rdi+38592], ymm6
vmovdqu64 YMMWORD PTR [rdi+38624], ymm7
mov eax, 14
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+35584], 144
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35328], 231
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+35616], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35360], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+35648], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35392], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+35680], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35424], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+35712], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35456], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+35744], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35488], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+35776], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35520], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+35808], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35552], 231
vpaddq ymm7, ymm7, ymm30
vmovdqa64 ymm8, ymm0
vmovdqa64 ymm9, ymm1
vmovdqa64 ymm10, ymm2
vmovdqa64 ymm11, ymm3
vmovdqa64 ymm12, ymm4
vmovdqa64 ymm13, ymm5
vmovdqa64 ymm14, ymm6
vmovdqa64 ymm15, ymm7
call 54f
vmovdqu64 YMMWORD PTR [rdi+38656], ymm0
vmovdqu64 YMMWORD PTR [rdi+38688], ymm1
vmovdqu64 YMMWORD PTR [rdi+38720], ymm2
vmovdqu64 YMMWORD PTR [rdi+38752], ymm3
vmovdqu64 YMMWORD PTR [rdi+38784], ymm4
vmovdqu64 YMMWORD PTR [rdi+38816], ymm5
vmovdqu64 YMMWORD PTR [rdi+38848], ymm6
vmovdqu64 YMMWORD PTR [rdi+38880], ymm7
mov eax, 14
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+35840], 144
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35584], 231
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+35872], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35616], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+35904], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35648], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+35936], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35680], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+35968], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35712], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+36000], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35744], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+36032], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35776], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+36064], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35808], 231
vpaddq ymm7, ymm7, ymm30
vmovdqa64 ymm8, ymm0
vmovdqa64 ymm9, ymm1
vmovdqa64 ymm10, ymm2
vmovdqa64 ymm11, ymm3
vmovdqa64 ymm12, ymm4
vmovdqa64 ymm13, ymm5
vmovdqa64 ymm14, ymm6
vmovdqa64 ymm15, ymm7
call 54f
vmovdqu64 YMMWORD PTR [rdi+38912], ymm0
vmovdqu64 YMMWORD PTR [rdi+38944], ymm1
vmovdqu64 YMMWORD PTR [rdi+38976], ymm2
vmovdqu64 YMMWORD PTR [rdi+39008], ymm3
vmovdqu64 YMMWORD PTR [rdi+39040], ymm4
vmovdqu64 YMMWORD PTR [rdi+39072], ymm5
vmovdqu64 YMMWORD PTR [rdi+39104], ymm6
vmovdqu64 YMMWORD PTR [rdi+39136], ymm7
mov eax, 14
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+36096], 144
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35840], 231
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+36128], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35872], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+36160], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35904], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+36192], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35936], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+36224], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+35968], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+36256], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36000], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+36288], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36032], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+36320], 144
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36064], 231
vpaddq ymm7, ymm7, ymm30
vmovdqa64 ymm8, ymm0
vmovdqa64 ymm9, ymm1
vmovdqa64 ymm10, ymm2
vmovdqa64 ymm11, ymm3
vmovdqa64 ymm12, ymm4
vmovdqa64 ymm13, ymm5
vmovdqa64 ymm14, ymm6
vmovdqa64 ymm15, ymm7
call 54f
vmovdqu64 YMMWORD PTR [rdi+39168], ymm0
vmovdqu64 YMMWORD PTR [rdi+39200], ymm1
vmovdqu64 YMMWORD PTR [rdi+39232], ymm2
vmovdqu64 YMMWORD PTR [rdi+39264], ymm3
vmovdqu64 YMMWORD PTR [rdi+39296], ymm4
vmovdqu64 YMMWORD PTR [rdi+39328], ymm5
vmovdqu64 YMMWORD PTR [rdi+39360], ymm6
vmovdqu64 YMMWORD PTR [rdi+39392], ymm7
mov eax, 6
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+36352], 208
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36096], 231
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34560], 36
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+36384], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36128], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34592], 36
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+36416], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36160], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34624], 36
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+36448], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36192], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34656], 36
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+36480], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36224], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34688], 36
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+36512], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36256], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34720], 36
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+36544], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36288], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34752], 36
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+36576], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36320], 231
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34784], 36
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+36352], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36096], 231
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34304], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+36384], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36128], 231
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34336], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+36416], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36160], 231
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34368], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+36448], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36192], 231
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34400], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+36480], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36224], 231
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34432], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+36512], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36256], 231
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34464], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+36544], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36288], 231
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34496], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+36576], 208
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36320], 231
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34528], 36
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+39424], ymm0
vmovdqu64 YMMWORD PTR [rdi+39456], ymm1
vmovdqu64 YMMWORD PTR [rdi+39488], ymm2
vmovdqu64 YMMWORD PTR [rdi+39520], ymm3
vmovdqu64 YMMWORD PTR [rdi+39552], ymm4
vmovdqu64 YMMWORD PTR [rdi+39584], ymm5
vmovdqu64 YMMWORD PTR [rdi+39616], ymm6
vmovdqu64 YMMWORD PTR [rdi+39648], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34304], 229
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34336], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34368], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34400], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34432], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34464], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+34496], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34528], 229
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 236
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36352], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36608], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36352], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36608], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87296]
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36384], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36640], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36384], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36640], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87328]
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36416], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36672], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36416], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36672], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87360]
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36448], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36704], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36448], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36704], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87392]
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36480], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36736], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36480], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36736], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87424]
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36512], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36768], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36512], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36768], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87456]
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36544], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36800], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36544], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36800], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87488]
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36576], 230
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36832], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36576], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36832], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87520]
call 54f
vmovdqu64 YMMWORD PTR [rdi+39680], ymm0
vmovdqu64 YMMWORD PTR [rdi+39712], ymm1
vmovdqu64 YMMWORD PTR [rdi+39744], ymm2
vmovdqu64 YMMWORD PTR [rdi+39776], ymm3
vmovdqu64 YMMWORD PTR [rdi+39808], ymm4
vmovdqu64 YMMWORD PTR [rdi+39840], ymm5
vmovdqu64 YMMWORD PTR [rdi+39872], ymm6
vmovdqu64 YMMWORD PTR [rdi+39904], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+36608], 32
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34304], 231
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34560], 212
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34336], 231
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34592], 212
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34368], 231
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34624], 212
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34400], 231
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34656], 212
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34432], 231
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34688], 212
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34464], 231
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34720], 212
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34496], 231
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34752], 212
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+34528], 231
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+34784], 212
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+29952], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36864], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29696], 100
vpaddq ymm8, ymm8, ymm30
mov eax, 5
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+36864], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87296]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+29984], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36896], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29728], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+36896], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87328]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+30016], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36928], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29760], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+36928], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87360]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+30048], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36960], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29792], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+36960], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87392]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+30080], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36992], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29824], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+36992], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87424]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+30112], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37024], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29856], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+37024], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87456]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+30144], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37056], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29888], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+37056], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87488]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+30176], 236
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37088], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+29920], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+37088], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87520]
call 54f
vmovdqu64 YMMWORD PTR [rdi+39936], ymm0
vmovdqu64 YMMWORD PTR [rdi+39968], ymm1
vmovdqu64 YMMWORD PTR [rdi+40000], ymm2
vmovdqu64 YMMWORD PTR [rdi+40032], ymm3
vmovdqu64 YMMWORD PTR [rdi+40064], ymm4
vmovdqu64 YMMWORD PTR [rdi+40096], ymm5
vmovdqu64 YMMWORD PTR [rdi+40128], ymm6
vmovdqu64 YMMWORD PTR [rdi+40160], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34560], 246
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34592], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34624], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34656], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34688], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34720], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+34752], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+34784], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 236
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36864], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37120], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37120], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87552]
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36896], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37152], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37152], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87584]
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36928], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37184], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37184], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87616]
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36960], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37216], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37216], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87648]
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36992], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37248], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37248], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87680]
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37024], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37280], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37280], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87712]
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37056], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37312], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37312], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87744]
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37088], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37344], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37344], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87776]
call 54f
vmovdqu64 YMMWORD PTR [rdi+40192], ymm0
vmovdqu64 YMMWORD PTR [rdi+40224], ymm1
vmovdqu64 YMMWORD PTR [rdi+40256], ymm2
vmovdqu64 YMMWORD PTR [rdi+40288], ymm3
vmovdqu64 YMMWORD PTR [rdi+40320], ymm4
vmovdqu64 YMMWORD PTR [rdi+40352], ymm5
vmovdqu64 YMMWORD PTR [rdi+40384], ymm6
vmovdqu64 YMMWORD PTR [rdi+40416], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34816], 212
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34848], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34880], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34912], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34944], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34976], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+35008], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+35040], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 236
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37120], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37376], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37376], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87552]
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37152], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37408], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37408], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87584]
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37184], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37440], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37440], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87616]
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37216], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37472], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37472], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87648]
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37248], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37504], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37504], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87680]
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37280], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37536], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37536], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87712]
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37312], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37568], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37568], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87744]
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 236
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37344], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37600], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37600], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87776]
call 54f
vmovdqu64 YMMWORD PTR [rdi+40448], ymm0
vmovdqu64 YMMWORD PTR [rdi+40480], ymm1
vmovdqu64 YMMWORD PTR [rdi+40512], ymm2
vmovdqu64 YMMWORD PTR [rdi+40544], ymm3
vmovdqu64 YMMWORD PTR [rdi+40576], ymm4
vmovdqu64 YMMWORD PTR [rdi+40608], ymm5
vmovdqu64 YMMWORD PTR [rdi+40640], ymm6
vmovdqu64 YMMWORD PTR [rdi+40672], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+34816], 246
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+34848], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+34880], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+34912], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+34944], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+34976], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+35008], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+35040], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 100
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37376], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37632], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37632], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87296]
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37408], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37664], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37664], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87328]
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37440], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37696], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37696], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87360]
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37472], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37728], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37728], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87392]
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37504], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37760], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37760], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87424]
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37536], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37792], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37792], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87456]
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37568], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37824], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37824], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87488]
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37600], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37856], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37856], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87520]
call 54f
vmovdqu64 YMMWORD PTR [rdi+40704], ymm0
vmovdqu64 YMMWORD PTR [rdi+40736], ymm1
vmovdqu64 YMMWORD PTR [rdi+40768], ymm2
vmovdqu64 YMMWORD PTR [rdi+40800], ymm3
vmovdqu64 YMMWORD PTR [rdi+40832], ymm4
vmovdqu64 YMMWORD PTR [rdi+40864], ymm5
vmovdqu64 YMMWORD PTR [rdi+40896], ymm6
vmovdqu64 YMMWORD PTR [rdi+40928], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+35072], 212
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+35104], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+35136], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+35168], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+35200], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+35232], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+35264], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+35296], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 100
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37632], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37888], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37888], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87296]
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37664], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37920], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37920], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87328]
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37696], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37952], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37952], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87360]
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37728], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+37984], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37984], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87392]
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37760], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38016], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38016], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87424]
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37792], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38048], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38048], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87456]
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37824], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38080], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38080], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87488]
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37856], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38112], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38112], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87520]
call 54f
vmovdqu64 YMMWORD PTR [rdi+40960], ymm0
vmovdqu64 YMMWORD PTR [rdi+40992], ymm1
vmovdqu64 YMMWORD PTR [rdi+41024], ymm2
vmovdqu64 YMMWORD PTR [rdi+41056], ymm3
vmovdqu64 YMMWORD PTR [rdi+41088], ymm4
vmovdqu64 YMMWORD PTR [rdi+41120], ymm5
vmovdqu64 YMMWORD PTR [rdi+41152], ymm6
vmovdqu64 YMMWORD PTR [rdi+41184], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+35072], 246
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+35104], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+35136], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+35168], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+35200], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+35232], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+35264], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+35296], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 100
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37888], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38144], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38144], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87552]
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37920], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38176], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38176], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87584]
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37952], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38208], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38208], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87616]
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37984], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38240], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38240], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87648]
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38016], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38272], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38272], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87680]
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38048], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38304], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38304], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87712]
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38080], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38336], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38336], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87744]
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38112], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38368], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38368], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87776]
call 54f
vmovdqu64 YMMWORD PTR [rdi+41216], ymm0
vmovdqu64 YMMWORD PTR [rdi+41248], ymm1
vmovdqu64 YMMWORD PTR [rdi+41280], ymm2
vmovdqu64 YMMWORD PTR [rdi+41312], ymm3
vmovdqu64 YMMWORD PTR [rdi+41344], ymm4
vmovdqu64 YMMWORD PTR [rdi+41376], ymm5
vmovdqu64 YMMWORD PTR [rdi+41408], ymm6
vmovdqu64 YMMWORD PTR [rdi+41440], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+35328], 212
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+35360], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+35392], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+35424], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+35456], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+35488], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+35520], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+35552], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 100
mov eax, 1
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38144], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38400], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38400], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87552]
vpermq ymm9{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38176], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38432], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38432], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87584]
vpermq ymm10{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38208], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38464], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38464], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87616]
vpermq ymm11{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38240], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38496], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38496], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87648]
vpermq ymm12{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38272], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38528], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38528], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87680]
vpermq ymm13{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38304], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38560], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38560], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87712]
vpermq ymm14{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38336], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38592], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38592], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87744]
vpermq ymm15{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 100
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38368], 231
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38624], 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38624], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87776]
call 54f
vmovdqu64 YMMWORD PTR [rdi+41472], ymm0
vmovdqu64 YMMWORD PTR [rdi+41504], ymm1
vmovdqu64 YMMWORD PTR [rdi+41536], ymm2
vmovdqu64 YMMWORD PTR [rdi+41568], ymm3
vmovdqu64 YMMWORD PTR [rdi+41600], ymm4
vmovdqu64 YMMWORD PTR [rdi+41632], ymm5
vmovdqu64 YMMWORD PTR [rdi+41664], ymm6
vmovdqu64 YMMWORD PTR [rdi+41696], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+35328], 246
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+35360], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+35392], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+35424], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+35456], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+35488], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+35520], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+35552], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+38400], 231
vpsllq ymm8, ymm8, 1
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38656], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 236
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36352], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36608], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84480]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+38432], 231
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38688], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 236
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36384], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36640], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84512]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+38464], 231
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38720], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 236
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36416], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36672], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84544]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+38496], 231
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38752], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 236
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36448], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36704], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84576]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+38528], 231
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38784], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 236
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36480], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36736], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84608]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+38560], 231
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38816], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 236
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36512], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36768], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84640]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+38592], 231
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38848], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 236
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36544], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36800], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84672]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+38624], 231
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38880], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 236
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36576], 231
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+36832], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84704]
call 54f
vmovdqu64 YMMWORD PTR [rdi+41728], ymm0
vmovdqu64 YMMWORD PTR [rdi+41760], ymm1
vmovdqu64 YMMWORD PTR [rdi+41792], ymm2
vmovdqu64 YMMWORD PTR [rdi+41824], ymm3
vmovdqu64 YMMWORD PTR [rdi+41856], ymm4
vmovdqu64 YMMWORD PTR [rdi+41888], ymm5
vmovdqu64 YMMWORD PTR [rdi+41920], ymm6
vmovdqu64 YMMWORD PTR [rdi+41952], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+35584], 212
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+35616], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+35648], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+35680], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+35712], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+35744], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+35776], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+35808], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+38656], 229
vpsllq ymm8, ymm8, 1
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+36864], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 236
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84480]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+38688], 229
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+36896], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 236
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84512]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+38720], 229
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+36928], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 236
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84544]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+38752], 229
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+36960], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 236
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84576]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+38784], 229
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+36992], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 236
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84608]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+38816], 229
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37024], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 236
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84640]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+38848], 229
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37056], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 236
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84672]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+38880], 229
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37088], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 236
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84704]
call 54f
vmovdqu64 YMMWORD PTR [rdi+41984], ymm0
vmovdqu64 YMMWORD PTR [rdi+42016], ymm1
vmovdqu64 YMMWORD PTR [rdi+42048], ymm2
vmovdqu64 YMMWORD PTR [rdi+42080], ymm3
vmovdqu64 YMMWORD PTR [rdi+42112], ymm4
vmovdqu64 YMMWORD PTR [rdi+42144], ymm5
vmovdqu64 YMMWORD PTR [rdi+42176], ymm6
vmovdqu64 YMMWORD PTR [rdi+42208], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+35584], 246
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+35616], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+35648], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+35680], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+35712], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+35744], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+35776], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+35808], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+38656], 231
vpsllq ymm8, ymm8, 1
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38912], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37120], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 236
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87552]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+38688], 231
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38944], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37152], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 236
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87584]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+38720], 231
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+38976], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37184], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 236
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87616]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+38752], 231
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39008], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37216], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 236
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87648]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+38784], 231
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39040], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37248], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 236
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87680]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+38816], 231
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39072], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37280], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 236
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87712]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+38848], 231
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39104], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37312], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 236
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87744]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+38880], 231
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39136], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37344], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 236
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87776]
call 54f
vmovdqu64 YMMWORD PTR [rdi+42240], ymm0
vmovdqu64 YMMWORD PTR [rdi+42272], ymm1
vmovdqu64 YMMWORD PTR [rdi+42304], ymm2
vmovdqu64 YMMWORD PTR [rdi+42336], ymm3
vmovdqu64 YMMWORD PTR [rdi+42368], ymm4
vmovdqu64 YMMWORD PTR [rdi+42400], ymm5
vmovdqu64 YMMWORD PTR [rdi+42432], ymm6
vmovdqu64 YMMWORD PTR [rdi+42464], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+35840], 212
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+35872], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+35904], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+35936], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+35968], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+36000], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+36032], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+36064], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+38912], 229
vpsllq ymm8, ymm8, 1
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37376], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 236
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87552]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+38944], 229
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37408], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 236
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87584]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+38976], 229
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37440], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 236
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87616]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+39008], 229
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37472], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 236
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87648]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+39040], 229
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37504], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 236
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87680]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+39072], 229
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37536], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 236
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87712]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+39104], 229
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37568], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 236
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87744]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+39136], 229
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37600], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 236
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87776]
call 54f
vmovdqu64 YMMWORD PTR [rdi+42496], ymm0
vmovdqu64 YMMWORD PTR [rdi+42528], ymm1
vmovdqu64 YMMWORD PTR [rdi+42560], ymm2
vmovdqu64 YMMWORD PTR [rdi+42592], ymm3
vmovdqu64 YMMWORD PTR [rdi+42624], ymm4
vmovdqu64 YMMWORD PTR [rdi+42656], ymm5
vmovdqu64 YMMWORD PTR [rdi+42688], ymm6
vmovdqu64 YMMWORD PTR [rdi+42720], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+35840], 246
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+35872], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+35904], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+35936], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+35968], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+36000], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+36032], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+36064], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+38912], 231
vpsllq ymm8, ymm8, 1
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39168], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37632], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 100
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84480]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+38944], 231
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39200], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37664], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 100
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84512]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+38976], 231
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39232], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37696], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 100
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84544]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+39008], 231
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39264], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37728], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 100
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84576]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+39040], 231
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39296], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37760], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 100
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84608]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+39072], 231
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39328], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37792], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 100
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84640]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+39104], 231
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39360], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37824], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 100
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84672]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+39136], 231
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39392], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37856], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 100
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84704]
call 54f
vmovdqu64 YMMWORD PTR [rdi+42752], ymm0
vmovdqu64 YMMWORD PTR [rdi+42784], ymm1
vmovdqu64 YMMWORD PTR [rdi+42816], ymm2
vmovdqu64 YMMWORD PTR [rdi+42848], ymm3
vmovdqu64 YMMWORD PTR [rdi+42880], ymm4
vmovdqu64 YMMWORD PTR [rdi+42912], ymm5
vmovdqu64 YMMWORD PTR [rdi+42944], ymm6
vmovdqu64 YMMWORD PTR [rdi+42976], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+36096], 212
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+36128], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+36160], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+36192], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+36224], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+36256], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+36288], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+36320], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+39168], 229
vpsllq ymm8, ymm8, 1
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37888], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29952], 100
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+84480]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+39200], 229
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37920], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29984], 100
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84512]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+39232], 229
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37952], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30016], 100
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84544]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+39264], 229
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+37984], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30048], 100
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84576]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+39296], 229
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38016], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30080], 100
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84608]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+39328], 229
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38048], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30112], 100
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84640]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+39360], 229
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38080], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30144], 100
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84672]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+39392], 229
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38112], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+30176], 100
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84704]
call 54f
vmovdqu64 YMMWORD PTR [rdi+43008], ymm0
vmovdqu64 YMMWORD PTR [rdi+43040], ymm1
vmovdqu64 YMMWORD PTR [rdi+43072], ymm2
vmovdqu64 YMMWORD PTR [rdi+43104], ymm3
vmovdqu64 YMMWORD PTR [rdi+43136], ymm4
vmovdqu64 YMMWORD PTR [rdi+43168], ymm5
vmovdqu64 YMMWORD PTR [rdi+43200], ymm6
vmovdqu64 YMMWORD PTR [rdi+43232], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+36096], 246
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+36128], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+36160], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+36192], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+36224], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+36256], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+36288], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+36320], 246
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
mov eax, 1
kmovw k3, eax
vpermq ymm8{{k3}}{{z}}, YMMWORD PTR [rdi+39168], 231
vpsllq ymm8, ymm8, 1
mov eax, 2
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30208], 236
vpaddq ymm8, ymm8, ymm30
mov eax, 4
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39424], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k6, eax
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29696], 228
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38144], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 100
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87552]
vpermq ymm9{{k3}}{{z}}, YMMWORD PTR [rdi+39200], 231
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30240], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39456], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29728], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38176], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 100
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87584]
vpermq ymm10{{k3}}{{z}}, YMMWORD PTR [rdi+39232], 231
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30272], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39488], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29760], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38208], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 100
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87616]
vpermq ymm11{{k3}}{{z}}, YMMWORD PTR [rdi+39264], 231
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30304], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39520], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29792], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38240], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 100
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87648]
vpermq ymm12{{k3}}{{z}}, YMMWORD PTR [rdi+39296], 231
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30336], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39552], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29824], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38272], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 100
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87680]
vpermq ymm13{{k3}}{{z}}, YMMWORD PTR [rdi+39328], 231
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30368], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39584], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29856], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38304], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 100
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87712]
vpermq ymm14{{k3}}{{z}}, YMMWORD PTR [rdi+39360], 231
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30400], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39616], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29888], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38336], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 100
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87744]
vpermq ymm15{{k3}}{{z}}, YMMWORD PTR [rdi+39392], 231
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+30432], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+39648], 196
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k6}}{{z}}, YMMWORD PTR [rdi+29920], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38368], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 100
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87776]
call 54f
vmovdqu64 YMMWORD PTR [rdi+43264], ymm0
vmovdqu64 YMMWORD PTR [rdi+43296], ymm1
vmovdqu64 YMMWORD PTR [rdi+43328], ymm2
vmovdqu64 YMMWORD PTR [rdi+43360], ymm3
vmovdqu64 YMMWORD PTR [rdi+43392], ymm4
vmovdqu64 YMMWORD PTR [rdi+43424], ymm5
vmovdqu64 YMMWORD PTR [rdi+43456], ymm6
vmovdqu64 YMMWORD PTR [rdi+43488], ymm7
mov eax, 5
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+36352], 212
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 32
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+36384], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 32
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+36416], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 32
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+36448], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 32
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+36480], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 32
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+36512], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 32
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+36544], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 32
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+36576], 212
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 32
vpaddq ymm7, ymm7, ymm30
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+39424], 229
vpsllq ymm8, ymm8, 1
mov eax, 2
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30208], 228
vpaddq ymm8, ymm8, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29696], 100
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38400], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29440], 100
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+87552]
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+39456], 229
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30240], 228
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29728], 100
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38432], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29472], 100
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+87584]
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+39488], 229
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30272], 228
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29760], 100
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38464], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29504], 100
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+87616]
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+39520], 229
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30304], 228
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29792], 100
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38496], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29536], 100
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+87648]
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+39552], 229
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30336], 228
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29824], 100
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38528], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29568], 100
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+87680]
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+39584], 229
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30368], 228
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29856], 100
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38560], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29600], 100
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+87712]
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+39616], 229
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30400], 228
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29888], 100
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38592], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29632], 100
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+87744]
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+39648], 229
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+30432], 228
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+29920], 100
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+38624], 228
vmovdqa64 ymm31, ymm30
vpsllq ymm31, ymm31, 1
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+29664], 100
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+87776]
call 54f
vmovdqu64 YMMWORD PTR [rdi+43520], ymm0
vmovdqu64 YMMWORD PTR [rdi+43552], ymm1
vmovdqu64 YMMWORD PTR [rdi+43584], ymm2
vmovdqu64 YMMWORD PTR [rdi+43616], ymm3
vmovdqu64 YMMWORD PTR [rdi+43648], ymm4
vmovdqu64 YMMWORD PTR [rdi+43680], ymm5
vmovdqu64 YMMWORD PTR [rdi+43712], ymm6
vmovdqu64 YMMWORD PTR [rdi+43744], ymm7
vmovdqu64 ymm0, YMMWORD PTR [rdi+30464]
vmovdqu64 ymm1, YMMWORD PTR [rdi+30496]
vmovdqu64 ymm2, YMMWORD PTR [rdi+30528]
vmovdqu64 ymm3, YMMWORD PTR [rdi+30560]
vmovdqu64 ymm4, YMMWORD PTR [rdi+30592]
vmovdqu64 ymm5, YMMWORD PTR [rdi+30624]
vmovdqu64 ymm6, YMMWORD PTR [rdi+30656]
vmovdqu64 ymm7, YMMWORD PTR [rdi+30688]
mov eax, 5
kmovw k1, eax
vpermq ymm8{{k1}}{{z}}, YMMWORD PTR [rdi+34560], 196
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39424], 236
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k1}}{{z}}, YMMWORD PTR [rdi+34592], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39456], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k1}}{{z}}, YMMWORD PTR [rdi+34624], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39488], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k1}}{{z}}, YMMWORD PTR [rdi+34656], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39520], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k1}}{{z}}, YMMWORD PTR [rdi+34688], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39552], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k1}}{{z}}, YMMWORD PTR [rdi+34720], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39584], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k1}}{{z}}, YMMWORD PTR [rdi+34752], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39616], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k1}}{{z}}, YMMWORD PTR [rdi+34784], 196
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39648], 236
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+43776], ymm0
vmovdqu64 YMMWORD PTR [rdi+43808], ymm1
vmovdqu64 YMMWORD PTR [rdi+43840], ymm2
vmovdqu64 YMMWORD PTR [rdi+43872], ymm3
vmovdqu64 YMMWORD PTR [rdi+43904], ymm4
vmovdqu64 YMMWORD PTR [rdi+43936], ymm5
vmovdqu64 YMMWORD PTR [rdi+43968], ymm6
vmovdqu64 YMMWORD PTR [rdi+44000], ymm7
mov eax, 10
kmovw k1, eax
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+39680], 160
mov eax, 1
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36352], 230
vpaddq ymm29, ymm29, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36608], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+39680], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36352], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36608], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44032], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+39712], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36384], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36640], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+39712], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36384], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36640], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44064], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+39744], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36416], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36672], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+39744], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36416], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36672], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44096], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+39776], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36448], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36704], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+39776], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36448], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36704], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44128], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+39808], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36480], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36736], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+39808], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36480], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36736], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44160], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+39840], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36512], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36768], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+39840], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36512], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36768], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44192], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+39872], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36544], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36800], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+39872], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36544], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36800], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44224], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+39904], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36576], 230
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36832], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+39904], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36576], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36832], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44256], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+39936], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36608], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36864], 212
vpaddq ymm29, ymm29, ymm30
mov eax, 5
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+36864], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+39936], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44288], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+39968], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36640], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36896], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+36896], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+39968], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44320], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40000], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36672], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36928], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+36928], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40000], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44352], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40032], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36704], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36960], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+36960], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40032], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44384], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40064], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36736], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36992], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+36992], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40064], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44416], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40096], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36768], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37024], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37024], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40096], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44448], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40128], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36800], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37056], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37056], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40128], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44480], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40160], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36832], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37088], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37088], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40160], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44512], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40192], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36864], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37120], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37120], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40192], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44544], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40224], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36896], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37152], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37152], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40224], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44576], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40256], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36928], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37184], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37184], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40256], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44608], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40288], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36960], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37216], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37216], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40288], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44640], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40320], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36992], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37248], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37248], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40320], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44672], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40352], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37024], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37280], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37280], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40352], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44704], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40384], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37056], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37312], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37312], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40384], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44736], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40416], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37088], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37344], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37344], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40416], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44768], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40448], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37120], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37376], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37376], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40448], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44800], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40480], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37152], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37408], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37408], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40480], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44832], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40512], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37184], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37440], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37440], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40512], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44864], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40544], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37216], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37472], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37472], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40544], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44896], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40576], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37248], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37504], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37504], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40576], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44928], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40608], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37280], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37536], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37536], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40608], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44960], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40640], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37312], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37568], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37568], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40640], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+44992], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40672], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37344], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37600], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37600], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40672], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45024], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40704], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37376], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37632], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37632], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40704], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45056], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40736], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37408], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37664], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37664], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40736], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45088], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40768], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37440], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37696], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37696], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40768], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45120], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40800], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37472], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37728], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37728], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40800], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45152], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40832], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37504], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37760], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37760], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40832], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45184], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40864], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37536], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37792], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37792], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40864], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45216], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40896], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37568], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37824], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37824], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40896], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45248], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40928], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37600], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37856], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37856], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40928], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45280], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40960], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37632], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37888], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37888], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40960], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45312], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+40992], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37664], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37920], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37920], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+40992], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45344], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41024], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37696], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37952], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37952], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41024], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45376], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41056], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37728], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+37984], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37984], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41056], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45408], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41088], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37760], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38016], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38016], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41088], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45440], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41120], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37792], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38048], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38048], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41120], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45472], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41152], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37824], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38080], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38080], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41152], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45504], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41184], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37856], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38112], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38112], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41184], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45536], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41216], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37888], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38144], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38144], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41216], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45568], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41248], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37920], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38176], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38176], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41248], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45600], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41280], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37952], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38208], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38208], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41280], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45632], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41312], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+37984], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38240], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38240], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41312], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45664], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41344], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38016], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38272], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38272], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41344], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45696], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41376], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38048], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38304], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38304], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41376], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45728], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41408], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38080], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38336], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38336], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41408], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45760], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41440], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38112], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38368], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38368], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41440], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45792], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41472], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38144], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38400], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38400], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41472], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45824], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41504], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38176], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38432], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38432], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41504], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45856], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41536], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38208], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38464], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38464], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41536], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45888], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41568], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38240], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38496], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38496], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41568], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45920], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41600], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38272], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38528], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38528], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41600], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45952], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41632], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38304], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38560], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38560], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41632], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+45984], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41664], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38336], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38592], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38592], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41664], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46016], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41696], 160
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38368], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38624], 212
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38624], 228
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41696], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46048], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41728], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41728], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38400], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38656], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36352], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36608], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46080], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41760], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41760], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38432], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38688], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36384], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36640], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46112], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41792], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41792], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38464], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38720], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36416], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36672], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46144], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41824], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41824], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38496], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38752], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36448], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36704], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46176], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41856], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41856], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38528], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38784], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36480], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36736], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46208], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41888], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41888], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38560], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38816], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36512], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36768], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46240], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41920], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41920], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38592], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38848], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36544], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36800], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46272], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+41952], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41952], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38624], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38880], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+36576], 231
vpsubq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+36832], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46304], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38656], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41984], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+41984], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+36864], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46336], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38688], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42016], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42016], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+36896], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46368], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38720], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42048], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42048], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+36928], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46400], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38752], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42080], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42080], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+36960], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46432], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38784], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42112], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42112], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+36992], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46464], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38816], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42144], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42144], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37024], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46496], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38848], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42176], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42176], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37056], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46528], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38880], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42208], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42208], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37088], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46560], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42240], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42240], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38656], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38912], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37120], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46592], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42272], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42272], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38688], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38944], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37152], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46624], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42304], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42304], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38720], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+38976], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37184], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46656], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42336], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42336], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38752], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39008], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37216], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46688], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42368], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42368], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38784], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39040], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37248], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46720], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42400], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42400], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38816], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39072], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37280], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46752], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42432], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42432], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38848], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39104], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37312], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46784], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42464], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42464], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38880], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39136], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37344], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46816], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38912], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42496], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42496], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37376], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46848], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38944], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42528], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42528], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37408], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46880], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+38976], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42560], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42560], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37440], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46912], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39008], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42592], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42592], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37472], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46944], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39040], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42624], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42624], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37504], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+46976], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39072], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42656], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42656], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37536], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47008], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39104], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42688], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42688], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37568], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47040], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39136], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42720], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42720], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37600], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47072], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42752], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42752], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38912], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39168], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37632], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47104], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42784], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42784], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38944], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39200], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37664], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47136], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42816], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42816], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+38976], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39232], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37696], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47168], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42848], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42848], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39008], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39264], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37728], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47200], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42880], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42880], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39040], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39296], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37760], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47232], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42912], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42912], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39072], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39328], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37792], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47264], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42944], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42944], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39104], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39360], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37824], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47296], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+42976], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+42976], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39136], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39392], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37856], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47328], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39168], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43008], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43008], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37888], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47360], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39200], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43040], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43040], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37920], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47392], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39232], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43072], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43072], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37952], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47424], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39264], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43104], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43104], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+37984], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47456], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39296], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43136], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43136], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38016], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47488], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39328], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43168], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43168], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38048], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47520], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39360], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43200], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43200], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38080], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47552], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39392], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43232], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43232], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38112], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47584], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+43264], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43264], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39168], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39424], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38144], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47616], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+43296], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43296], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39200], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39456], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38176], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47648], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+43328], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43328], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39232], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39488], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38208], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47680], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+43360], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43360], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39264], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39520], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38240], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47712], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+43392], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43392], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39296], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39552], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38272], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47744], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+43424], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43424], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39328], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39584], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38304], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47776], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+43456], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43456], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39360], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39616], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38336], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47808], ymm29
vpermq ymm29{{k1}}{{z}}, YMMWORD PTR [rdi+43488], 160
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43488], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+39392], 231
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+39648], 196
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38368], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47840], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39424], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43520], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43520], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38400], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47872], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39456], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43552], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43552], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38432], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47904], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39488], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43584], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43584], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38464], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47936], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39520], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43616], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43616], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38496], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+47968], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39552], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43648], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43648], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38528], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+48000], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39584], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43680], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43680], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38560], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+48032], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39616], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43712], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43712], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38592], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+48064], ymm29
vpermq ymm29{{k4}}{{z}}, YMMWORD PTR [rdi+39648], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43744], 160
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+43744], 228
vpaddq ymm29, ymm29, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+38624], 228
vpsubq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+48096], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+43776]
vmovdqu64 YMMWORD PTR [rdi+48128], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+43808]
vmovdqu64 YMMWORD PTR [rdi+48160], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+43840]
vmovdqu64 YMMWORD PTR [rdi+48192], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+43872]
vmovdqu64 YMMWORD PTR [rdi+48224], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+43904]
vmovdqu64 YMMWORD PTR [rdi+48256], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+43936]
vmovdqu64 YMMWORD PTR [rdi+48288], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+43968]
vmovdqu64 YMMWORD PTR [rdi+48320], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+44000]
vmovdqu64 YMMWORD PTR [rdi+48352], ymm29
vpermq ymm0, YMMWORD PTR [rdi+46336], 78
vpermq ymm1, YMMWORD PTR [rdi+46368], 78
vpermq ymm2, YMMWORD PTR [rdi+46400], 78
vpermq ymm3, YMMWORD PTR [rdi+46432], 78
vpermq ymm4, YMMWORD PTR [rdi+46464], 78
vpermq ymm5, YMMWORD PTR [rdi+46496], 78
vpermq ymm6, YMMWORD PTR [rdi+46528], 78
vpermq ymm7, YMMWORD PTR [rdi+46560], 78
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+9216], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+9224], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+9232], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+9240], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+9248], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+9256], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+9264], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+9272], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+9280], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+9288], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+9296], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+9304], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+9312], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+9320], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+9328], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+9336], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+9344], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+9352], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+9360], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+9368], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+9376], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+9384], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+9392], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+9400], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+9408], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+9416], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+9424], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+9432], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+9440], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+9448], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+9456], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+9464], rax
vpermq ymm0, YMMWORD PTR [rdi+46080], 78
vpermq ymm1, YMMWORD PTR [rdi+46112], 78
vpermq ymm2, YMMWORD PTR [rdi+46144], 78
vpermq ymm3, YMMWORD PTR [rdi+46176], 78
vpermq ymm4, YMMWORD PTR [rdi+46208], 78
vpermq ymm5, YMMWORD PTR [rdi+46240], 78
vpermq ymm6, YMMWORD PTR [rdi+46272], 78
vpermq ymm7, YMMWORD PTR [rdi+46304], 78
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+9472], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+9480], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+9488], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+9496], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+9504], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+9512], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+9520], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+9528], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+9536], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+9544], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+9552], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+9560], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+9568], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+9576], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+9584], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+9592], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+9600], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+9608], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+9616], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+9624], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+9632], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+9640], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+9648], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+9656], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+9664], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+9672], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+9680], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+9688], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+9696], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+9704], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+9712], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+9720], rax
vmovdqu64 ymm0, YMMWORD PTR [rdi+44032]
vmovdqu64 ymm1, YMMWORD PTR [rdi+44064]
vmovdqu64 ymm2, YMMWORD PTR [rdi+44096]
vmovdqu64 ymm3, YMMWORD PTR [rdi+44128]
vmovdqu64 ymm4, YMMWORD PTR [rdi+44160]
vmovdqu64 ymm5, YMMWORD PTR [rdi+44192]
vmovdqu64 ymm6, YMMWORD PTR [rdi+44224]
vmovdqu64 ymm7, YMMWORD PTR [rdi+44256]
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+9728], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+9736], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+9744], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+9752], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+9760], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+9768], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+9776], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+9784], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+9792], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+9800], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+9808], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+9816], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+9824], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+9832], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+9840], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+9848], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+9856], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+9864], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+9872], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+9880], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+9888], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+9896], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+9904], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+9912], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+9920], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+9928], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+9936], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+9944], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+9952], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+9960], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+9968], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+9976], rax
vmovdqu64 ymm0, YMMWORD PTR [rdi+44288]
vmovdqu64 ymm1, YMMWORD PTR [rdi+44320]
vmovdqu64 ymm2, YMMWORD PTR [rdi+44352]
vmovdqu64 ymm3, YMMWORD PTR [rdi+44384]
vmovdqu64 ymm4, YMMWORD PTR [rdi+44416]
vmovdqu64 ymm5, YMMWORD PTR [rdi+44448]
vmovdqu64 ymm6, YMMWORD PTR [rdi+44480]
vmovdqu64 ymm7, YMMWORD PTR [rdi+44512]
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+9984], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+9992], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+10000], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+10008], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+10016], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+10024], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+10032], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+10040], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+10048], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+10056], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+10064], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+10072], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+10080], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+10088], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+10096], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+10104], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+10112], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+10120], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+10128], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+10136], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+10144], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+10152], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+10160], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+10168], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+10176], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+10184], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+10192], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+10200], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+10208], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+10216], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+10224], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+10232], rax
vpermq ymm0, YMMWORD PTR [rdi+46848], 78
vpermq ymm1, YMMWORD PTR [rdi+46880], 78
vpermq ymm2, YMMWORD PTR [rdi+46912], 78
vpermq ymm3, YMMWORD PTR [rdi+46944], 78
vpermq ymm4, YMMWORD PTR [rdi+46976], 78
vpermq ymm5, YMMWORD PTR [rdi+47008], 78
vpermq ymm6, YMMWORD PTR [rdi+47040], 78
vpermq ymm7, YMMWORD PTR [rdi+47072], 78
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+10240], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+10248], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+10256], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+10264], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+10272], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+10280], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+10288], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+10296], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+10304], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+10312], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+10320], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+10328], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+10336], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+10344], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+10352], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+10360], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+10368], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+10376], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+10384], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+10392], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+10400], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+10408], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+10416], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+10424], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+10432], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+10440], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+10448], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+10456], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+10464], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+10472], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+10480], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+10488], rax
vpermq ymm0, YMMWORD PTR [rdi+46592], 78
vpermq ymm1, YMMWORD PTR [rdi+46624], 78
vpermq ymm2, YMMWORD PTR [rdi+46656], 78
vpermq ymm3, YMMWORD PTR [rdi+46688], 78
vpermq ymm4, YMMWORD PTR [rdi+46720], 78
vpermq ymm5, YMMWORD PTR [rdi+46752], 78
vpermq ymm6, YMMWORD PTR [rdi+46784], 78
vpermq ymm7, YMMWORD PTR [rdi+46816], 78
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+10496], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+10504], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+10512], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+10520], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+10528], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+10536], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+10544], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+10552], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+10560], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+10568], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+10576], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+10584], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+10592], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+10600], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+10608], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+10616], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+10624], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+10632], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+10640], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+10648], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+10656], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+10664], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+10672], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+10680], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+10688], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+10696], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+10704], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+10712], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+10720], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+10728], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+10736], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+10744], rax
vmovdqu64 ymm0, YMMWORD PTR [rdi+44544]
vmovdqu64 ymm1, YMMWORD PTR [rdi+44576]
vmovdqu64 ymm2, YMMWORD PTR [rdi+44608]
vmovdqu64 ymm3, YMMWORD PTR [rdi+44640]
vmovdqu64 ymm4, YMMWORD PTR [rdi+44672]
vmovdqu64 ymm5, YMMWORD PTR [rdi+44704]
vmovdqu64 ymm6, YMMWORD PTR [rdi+44736]
vmovdqu64 ymm7, YMMWORD PTR [rdi+44768]
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+10752], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+10760], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+10768], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+10776], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+10784], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+10792], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+10800], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+10808], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+10816], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+10824], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+10832], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+10840], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+10848], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+10856], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+10864], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+10872], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+10880], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+10888], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+10896], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+10904], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+10912], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+10920], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+10928], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+10936], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+10944], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+10952], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+10960], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+10968], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+10976], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+10984], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+10992], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+11000], rax
vmovdqu64 ymm0, YMMWORD PTR [rdi+44800]
vmovdqu64 ymm1, YMMWORD PTR [rdi+44832]
vmovdqu64 ymm2, YMMWORD PTR [rdi+44864]
vmovdqu64 ymm3, YMMWORD PTR [rdi+44896]
vmovdqu64 ymm4, YMMWORD PTR [rdi+44928]
vmovdqu64 ymm5, YMMWORD PTR [rdi+44960]
vmovdqu64 ymm6, YMMWORD PTR [rdi+44992]
vmovdqu64 ymm7, YMMWORD PTR [rdi+45024]
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+11008], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+11016], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+11024], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+11032], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+11040], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+11048], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+11056], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+11064], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+11072], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+11080], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+11088], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+11096], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+11104], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+11112], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+11120], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+11128], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+11136], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+11144], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+11152], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+11160], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+11168], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+11176], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+11184], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+11192], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+11200], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+11208], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+11216], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+11224], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+11232], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+11240], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+11248], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+11256], rax
vpermq ymm0, YMMWORD PTR [rdi+47360], 78
vpermq ymm1, YMMWORD PTR [rdi+47392], 78
vpermq ymm2, YMMWORD PTR [rdi+47424], 78
vpermq ymm3, YMMWORD PTR [rdi+47456], 78
vpermq ymm4, YMMWORD PTR [rdi+47488], 78
vpermq ymm5, YMMWORD PTR [rdi+47520], 78
vpermq ymm6, YMMWORD PTR [rdi+47552], 78
vpermq ymm7, YMMWORD PTR [rdi+47584], 78
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+11264], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+11272], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+11280], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+11288], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+11296], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+11304], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+11312], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+11320], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+11328], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+11336], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+11344], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+11352], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+11360], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+11368], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+11376], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+11384], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+11392], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+11400], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+11408], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+11416], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+11424], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+11432], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+11440], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+11448], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+11456], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+11464], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+11472], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+11480], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+11488], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+11496], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+11504], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+11512], rax
vpermq ymm0, YMMWORD PTR [rdi+47104], 78
vpermq ymm1, YMMWORD PTR [rdi+47136], 78
vpermq ymm2, YMMWORD PTR [rdi+47168], 78
vpermq ymm3, YMMWORD PTR [rdi+47200], 78
vpermq ymm4, YMMWORD PTR [rdi+47232], 78
vpermq ymm5, YMMWORD PTR [rdi+47264], 78
vpermq ymm6, YMMWORD PTR [rdi+47296], 78
vpermq ymm7, YMMWORD PTR [rdi+47328], 78
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+11520], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+11528], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+11536], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+11544], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+11552], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+11560], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+11568], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+11576], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+11584], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+11592], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+11600], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+11608], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+11616], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+11624], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+11632], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+11640], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+11648], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+11656], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+11664], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+11672], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+11680], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+11688], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+11696], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+11704], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+11712], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+11720], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+11728], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+11736], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+11744], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+11752], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+11760], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+11768], rax
vmovdqu64 ymm0, YMMWORD PTR [rdi+45056]
vmovdqu64 ymm1, YMMWORD PTR [rdi+45088]
vmovdqu64 ymm2, YMMWORD PTR [rdi+45120]
vmovdqu64 ymm3, YMMWORD PTR [rdi+45152]
vmovdqu64 ymm4, YMMWORD PTR [rdi+45184]
vmovdqu64 ymm5, YMMWORD PTR [rdi+45216]
vmovdqu64 ymm6, YMMWORD PTR [rdi+45248]
vmovdqu64 ymm7, YMMWORD PTR [rdi+45280]
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+11776], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+11784], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+11792], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+11800], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+11808], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+11816], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+11824], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+11832], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+11840], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+11848], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+11856], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+11864], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+11872], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+11880], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+11888], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+11896], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+11904], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+11912], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+11920], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+11928], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+11936], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+11944], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+11952], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+11960], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+11968], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+11976], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+11984], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+11992], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+12000], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+12008], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+12016], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+12024], rax
vmovdqu64 ymm0, YMMWORD PTR [rdi+45312]
vmovdqu64 ymm1, YMMWORD PTR [rdi+45344]
vmovdqu64 ymm2, YMMWORD PTR [rdi+45376]
vmovdqu64 ymm3, YMMWORD PTR [rdi+45408]
vmovdqu64 ymm4, YMMWORD PTR [rdi+45440]
vmovdqu64 ymm5, YMMWORD PTR [rdi+45472]
vmovdqu64 ymm6, YMMWORD PTR [rdi+45504]
vmovdqu64 ymm7, YMMWORD PTR [rdi+45536]
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+12032], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+12040], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+12048], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+12056], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+12064], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+12072], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+12080], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+12088], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+12096], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+12104], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+12112], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+12120], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+12128], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+12136], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+12144], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+12152], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+12160], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+12168], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+12176], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+12184], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+12192], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+12200], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+12208], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+12216], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+12224], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+12232], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+12240], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+12248], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+12256], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+12264], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+12272], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+12280], rax
vpermq ymm0, YMMWORD PTR [rdi+47872], 78
vpermq ymm1, YMMWORD PTR [rdi+47904], 78
vpermq ymm2, YMMWORD PTR [rdi+47936], 78
vpermq ymm3, YMMWORD PTR [rdi+47968], 78
vpermq ymm4, YMMWORD PTR [rdi+48000], 78
vpermq ymm5, YMMWORD PTR [rdi+48032], 78
vpermq ymm6, YMMWORD PTR [rdi+48064], 78
vpermq ymm7, YMMWORD PTR [rdi+48096], 78
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+12288], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+12296], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+12304], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+12312], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+12320], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+12328], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+12336], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+12344], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+12352], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+12360], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+12368], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+12376], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+12384], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+12392], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+12400], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+12408], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+12416], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+12424], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+12432], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+12440], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+12448], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+12456], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+12464], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+12472], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+12480], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+12488], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+12496], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+12504], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+12512], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+12520], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+12528], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+12536], rax
vpermq ymm0, YMMWORD PTR [rdi+47616], 78
vpermq ymm1, YMMWORD PTR [rdi+47648], 78
vpermq ymm2, YMMWORD PTR [rdi+47680], 78
vpermq ymm3, YMMWORD PTR [rdi+47712], 78
vpermq ymm4, YMMWORD PTR [rdi+47744], 78
vpermq ymm5, YMMWORD PTR [rdi+47776], 78
vpermq ymm6, YMMWORD PTR [rdi+47808], 78
vpermq ymm7, YMMWORD PTR [rdi+47840], 78
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+12544], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+12552], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+12560], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+12568], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+12576], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+12584], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+12592], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+12600], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+12608], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+12616], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+12624], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+12632], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+12640], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+12648], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+12656], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+12664], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+12672], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+12680], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+12688], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+12696], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+12704], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+12712], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+12720], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+12728], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+12736], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+12744], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+12752], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+12760], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+12768], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+12776], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+12784], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+12792], rax
vmovdqu64 ymm0, YMMWORD PTR [rdi+45568]
vmovdqu64 ymm1, YMMWORD PTR [rdi+45600]
vmovdqu64 ymm2, YMMWORD PTR [rdi+45632]
vmovdqu64 ymm3, YMMWORD PTR [rdi+45664]
vmovdqu64 ymm4, YMMWORD PTR [rdi+45696]
vmovdqu64 ymm5, YMMWORD PTR [rdi+45728]
vmovdqu64 ymm6, YMMWORD PTR [rdi+45760]
vmovdqu64 ymm7, YMMWORD PTR [rdi+45792]
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+12800], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+12808], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+12816], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+12824], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+12832], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+12840], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+12848], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+12856], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+12864], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+12872], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+12880], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+12888], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+12896], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+12904], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+12912], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+12920], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+12928], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+12936], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+12944], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+12952], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+12960], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+12968], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+12976], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+12984], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+12992], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+13000], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+13008], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+13016], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+13024], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+13032], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+13040], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+13048], rax
vmovdqu64 ymm0, YMMWORD PTR [rdi+45824]
vmovdqu64 ymm1, YMMWORD PTR [rdi+45856]
vmovdqu64 ymm2, YMMWORD PTR [rdi+45888]
vmovdqu64 ymm3, YMMWORD PTR [rdi+45920]
vmovdqu64 ymm4, YMMWORD PTR [rdi+45952]
vmovdqu64 ymm5, YMMWORD PTR [rdi+45984]
vmovdqu64 ymm6, YMMWORD PTR [rdi+46016]
vmovdqu64 ymm7, YMMWORD PTR [rdi+46048]
call 55f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov rax, QWORD PTR [rdi+48384]
mov QWORD PTR [rdi+13056], rax
mov rax, QWORD PTR [rdi+48416]
mov QWORD PTR [rdi+13064], rax
mov rax, QWORD PTR [rdi+48448]
mov QWORD PTR [rdi+13072], rax
mov rax, QWORD PTR [rdi+48480]
mov QWORD PTR [rdi+13080], rax
mov rax, QWORD PTR [rdi+48512]
mov QWORD PTR [rdi+13088], rax
mov rax, QWORD PTR [rdi+48544]
mov QWORD PTR [rdi+13096], rax
mov rax, QWORD PTR [rdi+48576]
mov QWORD PTR [rdi+13104], rax
mov rax, QWORD PTR [rdi+48608]
mov QWORD PTR [rdi+13112], rax
mov rax, QWORD PTR [rdi+48392]
mov QWORD PTR [rdi+13120], rax
mov rax, QWORD PTR [rdi+48424]
mov QWORD PTR [rdi+13128], rax
mov rax, QWORD PTR [rdi+48456]
mov QWORD PTR [rdi+13136], rax
mov rax, QWORD PTR [rdi+48488]
mov QWORD PTR [rdi+13144], rax
mov rax, QWORD PTR [rdi+48520]
mov QWORD PTR [rdi+13152], rax
mov rax, QWORD PTR [rdi+48552]
mov QWORD PTR [rdi+13160], rax
mov rax, QWORD PTR [rdi+48584]
mov QWORD PTR [rdi+13168], rax
mov rax, QWORD PTR [rdi+48616]
mov QWORD PTR [rdi+13176], rax
mov rax, QWORD PTR [rdi+48400]
mov QWORD PTR [rdi+13184], rax
mov rax, QWORD PTR [rdi+48432]
mov QWORD PTR [rdi+13192], rax
mov rax, QWORD PTR [rdi+48464]
mov QWORD PTR [rdi+13200], rax
mov rax, QWORD PTR [rdi+48496]
mov QWORD PTR [rdi+13208], rax
mov rax, QWORD PTR [rdi+48528]
mov QWORD PTR [rdi+13216], rax
mov rax, QWORD PTR [rdi+48560]
mov QWORD PTR [rdi+13224], rax
mov rax, QWORD PTR [rdi+48592]
mov QWORD PTR [rdi+13232], rax
mov rax, QWORD PTR [rdi+48624]
mov QWORD PTR [rdi+13240], rax
mov rax, QWORD PTR [rdi+48408]
mov QWORD PTR [rdi+13248], rax
mov rax, QWORD PTR [rdi+48440]
mov QWORD PTR [rdi+13256], rax
mov rax, QWORD PTR [rdi+48472]
mov QWORD PTR [rdi+13264], rax
mov rax, QWORD PTR [rdi+48504]
mov QWORD PTR [rdi+13272], rax
mov rax, QWORD PTR [rdi+48536]
mov QWORD PTR [rdi+13280], rax
mov rax, QWORD PTR [rdi+48568]
mov QWORD PTR [rdi+13288], rax
mov rax, QWORD PTR [rdi+48600]
mov QWORD PTR [rdi+13296], rax
mov rax, QWORD PTR [rdi+48632]
mov QWORD PTR [rdi+13304], rax
vpermq ymm0, YMMWORD PTR [rdi+48128], 229
vpermq ymm1, YMMWORD PTR [rdi+48160], 229
vpermq ymm2, YMMWORD PTR [rdi+48192], 229
vpermq ymm3, YMMWORD PTR [rdi+48224], 229
vpermq ymm4, YMMWORD PTR [rdi+48256], 229
vpermq ymm5, YMMWORD PTR [rdi+48288], 229
vpermq ymm6, YMMWORD PTR [rdi+48320], 229
vpermq ymm7, YMMWORD PTR [rdi+48352], 229
vpbroadcastq ymm8, QWORD PTR [rdi+8256]
vpbroadcastq ymm9, QWORD PTR [rdi+8264]
vpbroadcastq ymm10, QWORD PTR [rdi+8272]
vpbroadcastq ymm11, QWORD PTR [rdi+8280]
vpbroadcastq ymm12, QWORD PTR [rdi+8288]
vpbroadcastq ymm13, QWORD PTR [rdi+8296]
vpbroadcastq ymm14, QWORD PTR [rdi+8304]
vpbroadcastq ymm15, QWORD PTR [rdi+8312]
call 54f
vmovdqu64 YMMWORD PTR [rdi+48384], ymm0
vmovdqu64 YMMWORD PTR [rdi+48416], ymm1
vmovdqu64 YMMWORD PTR [rdi+48448], ymm2
vmovdqu64 YMMWORD PTR [rdi+48480], ymm3
vmovdqu64 YMMWORD PTR [rdi+48512], ymm4
vmovdqu64 YMMWORD PTR [rdi+48544], ymm5
vmovdqu64 YMMWORD PTR [rdi+48576], ymm6
vmovdqu64 YMMWORD PTR [rdi+48608], ymm7
mov ecx, 63
mov rax, QWORD PTR [rdi+8360]
shr rax, cl
and eax, 1
mov r8d, eax
xor edx, edx
mov r9, QWORD PTR [rdi+8320]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
or edx, r9d
mov r9, QWORD PTR [rdi+8328]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 1
or edx, r9d
mov r9, QWORD PTR [rdi+8336]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 2
or edx, r9d
mov r9, QWORD PTR [rdi+8344]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 3
or edx, r9d
mov r9, QWORD PTR [rdi+8352]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 4
or edx, r9d
sub rax, 1
vpbroadcastq zmm0, rdx
vpbroadcastq zmm9, rax
vpxorq zmm1, zmm1, zmm1
mov eax, 1
vpbroadcastq zmm2, rax
lea r9, [rdi+9216]
mov r11d, 16
68:
vpcmpeqq k1, zmm0, zmm1
vmovdqu64 zmm4{{k1}}, ZMMWORD PTR [r9+0]
vmovdqu64 zmm6{{k1}}, ZMMWORD PTR [r9+64]
vpaddq zmm1, zmm1, zmm2
vpcmpeqq k1, zmm0, zmm1
vmovdqu64 zmm4{{k1}}, ZMMWORD PTR [r9+128]
vmovdqu64 zmm6{{k1}}, ZMMWORD PTR [r9+192]
vpaddq zmm1, zmm1, zmm2
add r9, 256
sub r11d, 1
jne 68b
vpxorq zmm6, zmm6, zmm9
vpsubq zmm6, zmm6, zmm9
vmovdqu64 ZMMWORD PTR [rdi+8576], zmm4
vmovdqu64 ZMMWORD PTR [rdi+8640], zmm6
vmovdqu64 ymm29, YMMWORD PTR [rdi+8576]
vmovdqu64 YMMWORD PTR [rdi+8448], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8608]
vmovdqu64 YMMWORD PTR [rdi+8480], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8640]
vmovdqu64 YMMWORD PTR [rdi+8512], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8672]
vmovdqu64 YMMWORD PTR [rdi+8544], ymm29
mov eax, 14
kmovw k1, eax
vpbroadcastq ymm29{{k1}}{{z}}, QWORD PTR [rdi+8192]
vmovdqu64 YMMWORD PTR [rdi+49408], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+49440], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+49472], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+49504], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+49536], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+49568], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+49600], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+49632], ymm29
mov eax, 1
kmovw k2, eax
vpermq ymm29{{k2}}{{z}}, YMMWORD PTR [rdi+48384], 228
mov eax, 2
kmovw k3, eax
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8192]
vpaddq ymm29, ymm29, ymm30
mov eax, 4
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48128], 196
vpaddq ymm29, ymm29, ymm30
mov eax, 8
kmovw k5, eax
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8448]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+49664], ymm29
vpermq ymm29{{k2}}{{z}}, YMMWORD PTR [rdi+48416], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48160], 196
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8456]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+49696], ymm29
vpermq ymm29{{k2}}{{z}}, YMMWORD PTR [rdi+48448], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48192], 196
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8464]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+49728], ymm29
vpermq ymm29{{k2}}{{z}}, YMMWORD PTR [rdi+48480], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48224], 196
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8472]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+49760], ymm29
vpermq ymm29{{k2}}{{z}}, YMMWORD PTR [rdi+48512], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48256], 196
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8480]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+49792], ymm29
vpermq ymm29{{k2}}{{z}}, YMMWORD PTR [rdi+48544], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48288], 196
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8488]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+49824], ymm29
vpermq ymm29{{k2}}{{z}}, YMMWORD PTR [rdi+48576], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48320], 196
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8496]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+49856], ymm29
vpermq ymm29{{k2}}{{z}}, YMMWORD PTR [rdi+48608], 228
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48352], 196
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8504]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+49888], ymm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8704], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8712], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8720], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8728], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8736], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8744], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8752], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8760], xmm29
mov ebx, 63
69:
lea ecx, [rbx-1]
and ecx, 63
mov rax, QWORD PTR [rdi+8360]
shr rax, cl
and eax, 1
mov r8d, eax
xor edx, edx
mov r9, QWORD PTR [rdi+8320]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
or edx, r9d
mov r9, QWORD PTR [rdi+8328]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 1
or edx, r9d
mov r9, QWORD PTR [rdi+8336]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 2
or edx, r9d
mov r9, QWORD PTR [rdi+8344]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 3
or edx, r9d
mov r9, QWORD PTR [rdi+8352]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 4
or edx, r9d
sub rax, 1
vpbroadcastq zmm0, rdx
vpbroadcastq zmm9, rax
vpxorq zmm1, zmm1, zmm1
mov eax, 1
vpbroadcastq zmm2, rax
lea r9, [rdi+9216]
mov r11d, 16
70:
vpcmpeqq k1, zmm0, zmm1
vmovdqu64 zmm4{{k1}}, ZMMWORD PTR [r9+0]
vmovdqu64 zmm6{{k1}}, ZMMWORD PTR [r9+64]
vpaddq zmm1, zmm1, zmm2
vpcmpeqq k1, zmm0, zmm1
vmovdqu64 zmm4{{k1}}, ZMMWORD PTR [r9+128]
vmovdqu64 zmm6{{k1}}, ZMMWORD PTR [r9+192]
vpaddq zmm1, zmm1, zmm2
add r9, 256
sub r11d, 1
jne 70b
vpxorq zmm6, zmm6, zmm9
vpsubq zmm6, zmm6, zmm9
vmovdqu64 ZMMWORD PTR [rdi+8576], zmm4
vmovdqu64 ZMMWORD PTR [rdi+8640], zmm6
mov eax, 9
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+49664], 231
mov eax, 10
kmovw k2, eax
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8512]
vpaddq ymm0, ymm0, ymm30
mov eax, 12
kmovw k3, eax
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8704]
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49664], 230
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49408], 228
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+87808]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+49696], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8520]
vpaddq ymm1, ymm1, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8712]
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49696], 230
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49440], 228
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+87840]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+49728], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8528]
vpaddq ymm2, ymm2, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8720]
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49728], 230
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49472], 228
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+87872]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+49760], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8536]
vpaddq ymm3, ymm3, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8728]
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49760], 230
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49504], 228
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+87904]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+49792], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8544]
vpaddq ymm4, ymm4, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8736]
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49792], 230
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49536], 228
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+87936]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+49824], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8552]
vpaddq ymm5, ymm5, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8744]
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49824], 230
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49568], 228
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+87968]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+49856], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8560]
vpaddq ymm6, ymm6, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8752]
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49856], 230
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49600], 228
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+88000]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+49888], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8568]
vpaddq ymm7, ymm7, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8760]
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49888], 230
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49632], 228
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+88032]
vpermq ymm8, YMMWORD PTR [rdi+49664], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49664], 230
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49408], 228
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+82944]
vpermq ymm9, YMMWORD PTR [rdi+49696], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49696], 230
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49440], 228
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+82976]
vpermq ymm10, YMMWORD PTR [rdi+49728], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49728], 230
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49472], 228
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+83008]
vpermq ymm11, YMMWORD PTR [rdi+49760], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49760], 230
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49504], 228
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+83040]
vpermq ymm12, YMMWORD PTR [rdi+49792], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49792], 230
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49536], 228
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+83072]
vpermq ymm13, YMMWORD PTR [rdi+49824], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49824], 230
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49568], 228
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+83104]
vpermq ymm14, YMMWORD PTR [rdi+49856], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49856], 230
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49600], 228
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+83136]
vpermq ymm15, YMMWORD PTR [rdi+49888], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49888], 230
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49632], 228
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+83168]
call 54f
vmovdqu64 YMMWORD PTR [rdi+48640], ymm0
vmovdqu64 YMMWORD PTR [rdi+48672], ymm1
vmovdqu64 YMMWORD PTR [rdi+48704], ymm2
vmovdqu64 YMMWORD PTR [rdi+48736], ymm3
vmovdqu64 YMMWORD PTR [rdi+48768], ymm4
vmovdqu64 YMMWORD PTR [rdi+48800], ymm5
vmovdqu64 YMMWORD PTR [rdi+48832], ymm6
vmovdqu64 YMMWORD PTR [rdi+48864], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+48640], 225
mov eax, 9
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48640], 230
vpaddq ymm0, ymm0, ymm30
mov eax, 12
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49664], 244
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49664], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49664], 228
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49408], 196
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+88064]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+48672], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48672], 230
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49696], 244
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49696], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49696], 228
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49440], 196
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+88096]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+48704], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48704], 230
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49728], 244
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49728], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49728], 228
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49472], 196
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+88128]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+48736], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48736], 230
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49760], 244
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49760], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49760], 228
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49504], 196
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+88160]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+48768], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48768], 230
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49792], 244
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49792], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49792], 228
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49536], 196
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+88192]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+48800], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48800], 230
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49824], 244
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49824], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49824], 228
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49568], 196
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+88224]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+48832], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48832], 230
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49856], 244
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49856], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49856], 228
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49600], 196
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+88256]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+48864], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48864], 230
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49888], 244
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49888], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49888], 228
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49632], 196
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+88288]
mov eax, 14
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+49664], 200
vpsllq ymm8, ymm8, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48640], 229
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48640], 230
vpaddq ymm8, ymm8, ymm30
mov eax, 10
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49664], 236
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49408], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49664], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48640], 228
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+83968]
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+49696], 200
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48672], 229
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48672], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49696], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49440], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49696], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48672], 228
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+84000]
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+49728], 200
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48704], 229
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48704], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49728], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49472], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49728], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48704], 228
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+84032]
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+49760], 200
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48736], 229
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48736], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49760], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49504], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49760], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48736], 228
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+84064]
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+49792], 200
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48768], 229
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48768], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49792], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49536], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49792], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48768], 228
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+84096]
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+49824], 200
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48800], 229
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48800], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49824], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49568], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49824], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48800], 228
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+84128]
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+49856], 200
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48832], 229
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48832], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49856], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49600], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49856], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48832], 228
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+84160]
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+49888], 200
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48864], 229
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48864], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49888], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+49632], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49888], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48864], 228
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+84192]
call 54f
vmovdqu64 YMMWORD PTR [rdi+48896], ymm0
vmovdqu64 YMMWORD PTR [rdi+48928], ymm1
vmovdqu64 YMMWORD PTR [rdi+48960], ymm2
vmovdqu64 YMMWORD PTR [rdi+48992], ymm3
vmovdqu64 YMMWORD PTR [rdi+49024], ymm4
vmovdqu64 YMMWORD PTR [rdi+49056], ymm5
vmovdqu64 YMMWORD PTR [rdi+49088], ymm6
vmovdqu64 YMMWORD PTR [rdi+49120], ymm7
mov eax, 9
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+48640], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+48640], 230
vpaddq ymm0, ymm0, ymm30
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48896], 224
vpaddq ymm0, ymm0, ymm30
mov eax, 12
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48896], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49664], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48896], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+81920]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+48672], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+48672], 230
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48928], 224
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48928], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49696], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48928], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+81952]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+48704], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+48704], 230
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48960], 224
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48960], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49728], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48960], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+81984]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+48736], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+48736], 230
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48992], 224
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48992], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49760], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48992], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+82016]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+48768], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+48768], 230
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49024], 224
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49024], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49792], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49024], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+82048]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+48800], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+48800], 230
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49056], 224
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49056], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49824], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49056], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+82080]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+48832], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+48832], 230
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49088], 224
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49088], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49856], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49088], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+82112]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+48864], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+48864], 230
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49120], 224
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49120], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49888], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49120], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+82144]
mov eax, 11
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+48896], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48640], 196
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48896], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+82176]
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+48928], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48672], 196
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48928], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+82208]
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+48960], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48704], 196
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48960], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+82240]
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+48992], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48736], 196
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+48992], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+82272]
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+49024], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48768], 196
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49024], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+82304]
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+49056], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48800], 196
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49056], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+82336]
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+49088], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48832], 196
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49088], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+82368]
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+49120], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48864], 196
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49120], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+82400]
call 54f
vmovdqu64 YMMWORD PTR [rdi+49152], ymm0
vmovdqu64 YMMWORD PTR [rdi+49184], ymm1
vmovdqu64 YMMWORD PTR [rdi+49216], ymm2
vmovdqu64 YMMWORD PTR [rdi+49248], ymm3
vmovdqu64 YMMWORD PTR [rdi+49280], ymm4
vmovdqu64 YMMWORD PTR [rdi+49312], ymm5
vmovdqu64 YMMWORD PTR [rdi+49344], ymm6
vmovdqu64 YMMWORD PTR [rdi+49376], ymm7
mov eax, 1
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+48896], 230
vpsllq ymm0, ymm0, 2
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49664], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49152], 212
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49408], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48640], 232
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+88320]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+48928], 230
vpsllq ymm1, ymm1, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49696], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49184], 212
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49440], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48672], 232
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+88352]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+48960], 230
vpsllq ymm2, ymm2, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49728], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49216], 212
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49472], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48704], 232
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+88384]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+48992], 230
vpsllq ymm3, ymm3, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49760], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49248], 212
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49504], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48736], 232
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+88416]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+49024], 230
vpsllq ymm4, ymm4, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49792], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49280], 212
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49536], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48768], 232
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+88448]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+49056], 230
vpsllq ymm5, ymm5, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49824], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49312], 212
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49568], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48800], 232
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+88480]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+49088], 230
vpsllq ymm6, ymm6, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49856], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49344], 212
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49600], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48832], 232
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+88512]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+49120], 230
vpsllq ymm7, ymm7, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49888], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49376], 212
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+49632], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+48864], 232
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+88544]
mov eax, 11
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+49152], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49152], 230
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49152], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48896], 196
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48896], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+79872]
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+49184], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49184], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49184], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48928], 196
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48928], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rdi+79904]
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+49216], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49216], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49216], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48960], 196
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48960], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rdi+79936]
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+49248], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49248], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49248], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48992], 196
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+48992], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rdi+79968]
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+49280], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49280], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49280], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49024], 196
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49024], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rdi+80000]
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+49312], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49312], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49312], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49056], 196
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49056], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rdi+80032]
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+49344], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49344], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49344], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49088], 196
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49088], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rdi+80064]
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+49376], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49376], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49376], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49120], 196
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49120], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rdi+80096]
call 54f
vmovdqu64 YMMWORD PTR [rdi+49408], ymm0
vmovdqu64 YMMWORD PTR [rdi+49440], ymm1
vmovdqu64 YMMWORD PTR [rdi+49472], ymm2
vmovdqu64 YMMWORD PTR [rdi+49504], ymm3
vmovdqu64 YMMWORD PTR [rdi+49536], ymm4
vmovdqu64 YMMWORD PTR [rdi+49568], ymm5
vmovdqu64 YMMWORD PTR [rdi+49600], ymm6
vmovdqu64 YMMWORD PTR [rdi+49632], ymm7
mov eax, 1
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+49152], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49152], 230
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49664], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8448]
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8576]
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+49184], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49184], 230
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49696], 228
vpaddq ymm1, ymm1, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8456]
vpaddq ymm1, ymm1, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8584]
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+49216], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49216], 230
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49728], 228
vpaddq ymm2, ymm2, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8464]
vpaddq ymm2, ymm2, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8592]
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+49248], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49248], 230
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49760], 228
vpaddq ymm3, ymm3, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8472]
vpaddq ymm3, ymm3, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8600]
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+49280], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49280], 230
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49792], 228
vpaddq ymm4, ymm4, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8480]
vpaddq ymm4, ymm4, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8608]
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+49312], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49312], 230
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49824], 228
vpaddq ymm5, ymm5, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8488]
vpaddq ymm5, ymm5, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8616]
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+49344], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49344], 230
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49856], 228
vpaddq ymm6, ymm6, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8496]
vpaddq ymm6, ymm6, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8624]
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+49376], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49376], 230
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49888], 228
vpaddq ymm7, ymm7, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8504]
vpaddq ymm7, ymm7, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8632]
vpaddq ymm7, ymm7, ymm30
mov eax, 14
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+49408], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49408], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49152], 229
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+49440], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49440], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49184], 229
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+49472], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49472], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49216], 229
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+49504], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49504], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49248], 229
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+49536], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49536], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49280], 229
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+49568], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49568], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49312], 229
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+49600], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49600], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49344], 229
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+49632], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49632], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49376], 229
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+49664], ymm0
vmovdqu64 YMMWORD PTR [rdi+49696], ymm1
vmovdqu64 YMMWORD PTR [rdi+49728], ymm2
vmovdqu64 YMMWORD PTR [rdi+49760], ymm3
vmovdqu64 YMMWORD PTR [rdi+49792], ymm4
vmovdqu64 YMMWORD PTR [rdi+49824], ymm5
vmovdqu64 YMMWORD PTR [rdi+49856], ymm6
vmovdqu64 YMMWORD PTR [rdi+49888], ymm7
vmovdqu64 ymm29, YMMWORD PTR [rdi+8512]
vmovdqu64 YMMWORD PTR [rdi+8704], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8544]
vmovdqu64 YMMWORD PTR [rdi+8736], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8576]
vmovdqu64 YMMWORD PTR [rdi+8448], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8608]
vmovdqu64 YMMWORD PTR [rdi+8480], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8640]
vmovdqu64 YMMWORD PTR [rdi+8512], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8672]
vmovdqu64 YMMWORD PTR [rdi+8544], ymm29
sub ebx, 1
jns 69b
mov eax, 9
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+49408], 231
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49664], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 12
kmovw k3, eax
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8704]
vpaddq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+88576]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+49440], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49696], 228
vpaddq ymm1, ymm1, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8712]
vpaddq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+88608]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+49472], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49728], 228
vpaddq ymm2, ymm2, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8720]
vpaddq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+88640]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+49504], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49760], 228
vpaddq ymm3, ymm3, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8728]
vpaddq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+88672]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+49536], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49792], 228
vpaddq ymm4, ymm4, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8736]
vpaddq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+88704]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+49568], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49824], 228
vpaddq ymm5, ymm5, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8744]
vpaddq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+88736]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+49600], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49856], 228
vpaddq ymm6, ymm6, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8752]
vpaddq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+88768]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+49632], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49888], 228
vpaddq ymm7, ymm7, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8760]
vpaddq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+88800]
mov eax, 11
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+48128], 238
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49664], 212
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+48160], 238
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49696], 212
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+48192], 238
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49728], 212
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+48224], 238
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49760], 212
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+48256], 238
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49792], 212
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+48288], 238
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49824], 212
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+48320], 238
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49856], 212
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+48352], 238
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+49888], 212
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+49920], ymm0
vmovdqu64 YMMWORD PTR [rdi+49952], ymm1
vmovdqu64 YMMWORD PTR [rdi+49984], ymm2
vmovdqu64 YMMWORD PTR [rdi+50016], ymm3
vmovdqu64 YMMWORD PTR [rdi+50048], ymm4
vmovdqu64 YMMWORD PTR [rdi+50080], ymm5
vmovdqu64 YMMWORD PTR [rdi+50112], ymm6
vmovdqu64 YMMWORD PTR [rdi+50144], ymm7
mov eax, 13
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+49664], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49408], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49664], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49920], 232
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rdi+88320]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+49696], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49440], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49696], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49952], 232
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rdi+88352]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+49728], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49472], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49728], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49984], 232
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rdi+88384]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+49760], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49504], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49760], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+50016], 232
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rdi+88416]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+49792], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49536], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49792], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+50048], 232
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rdi+88448]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+49824], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49568], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49824], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+50080], 232
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rdi+88480]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+49856], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49600], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49856], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+50112], 232
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rdi+88512]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+49888], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+49632], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49888], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+50144], 232
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rdi+88544]
vmovdqu64 ymm8, YMMWORD PTR [rdi+49920]
vmovdqu64 ymm9, YMMWORD PTR [rdi+49952]
vmovdqu64 ymm10, YMMWORD PTR [rdi+49984]
vmovdqu64 ymm11, YMMWORD PTR [rdi+50016]
vmovdqu64 ymm12, YMMWORD PTR [rdi+50048]
vmovdqu64 ymm13, YMMWORD PTR [rdi+50080]
vmovdqu64 ymm14, YMMWORD PTR [rdi+50112]
vmovdqu64 ymm15, YMMWORD PTR [rdi+50144]
call 54f
vmovdqu64 YMMWORD PTR [rdi+50176], ymm0
vmovdqu64 YMMWORD PTR [rdi+50208], ymm1
vmovdqu64 YMMWORD PTR [rdi+50240], ymm2
vmovdqu64 YMMWORD PTR [rdi+50272], ymm3
vmovdqu64 YMMWORD PTR [rdi+50304], ymm4
vmovdqu64 YMMWORD PTR [rdi+50336], ymm5
vmovdqu64 YMMWORD PTR [rdi+50368], ymm6
vmovdqu64 YMMWORD PTR [rdi+50400], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+50176], 228
vpsllq ymm0, ymm0, 1
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49920], 196
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+50208], 228
vpsllq ymm1, ymm1, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49952], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+50240], 228
vpsllq ymm2, ymm2, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+49984], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+50272], 228
vpsllq ymm3, ymm3, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+50016], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+50304], 228
vpsllq ymm4, ymm4, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+50048], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+50336], 228
vpsllq ymm5, ymm5, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+50080], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+50368], 228
vpsllq ymm6, ymm6, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+50112], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+50400], 228
vpsllq ymm7, ymm7, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+50144], 196
vpaddq ymm7, ymm7, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm0, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm1, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpaddq ymm29, ymm2, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+32]
vpaddq ymm28, ymm3, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10+32]
vpaddq ymm27, ymm4, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10+32]
vpaddq ymm26, ymm5, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm6, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10+32]
vpaddq ymm24, ymm7, ymm24
vpsrlq ymm23, ymm24, 48
vpsllq ymm22, ymm23, 32
vmovdqu64 ymm21, YMMWORD PTR [r10+96]
vpandq ymm21, ymm24, ymm21
vpsubq ymm31, ymm31, ymm22
vpaddq ymm31, ymm31, ymm23
vpaddq ymm29, ymm29, ymm22
vpaddq ymm29, ymm29, ymm23
vmovdqu64 ymm0, YMMWORD PTR [r10+96]
vpandq ymm0, ymm31, ymm0
vmovdqu64 ymm24, YMMWORD PTR [r10+96]
vpandq ymm24, ymm30, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+96]
vpandq ymm23, ymm29, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+96]
vpandq ymm22, ymm28, ymm22
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm27, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+96]
vpandq ymm19, ymm26, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+96]
vpandq ymm18, ymm25, ymm18
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 48
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 48
vpsrlq ymm27, ymm27, 48
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 48
vpaddq ymm1, ymm24, ymm31
vpaddq ymm2, ymm23, ymm30
vpaddq ymm3, ymm22, ymm29
vpaddq ymm4, ymm20, ymm28
vpaddq ymm5, ymm19, ymm27
vpaddq ymm6, ymm18, ymm26
vpaddq ymm7, ymm21, ymm25
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vzeroupper
movq xmm10, rsi
mov rax, QWORD PTR [rdi+3040]
mov rcx, QWORD PTR [rdi+3104]
mov rdx, QWORD PTR [rdi+3168]
mov r14, QWORD PTR [rdi+3232]
mov r8, rax
shl r8, 48
shr rax, 16
mov r9, rcx
shl r9, 16
shr rcx, 48
mov r10, rdx
shl r10, 48
or r10, rcx
shr rdx, 16
mov r11, r14
shl r11, 16
shr r14, 48
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], rax
mov QWORD PTR [rdi+752], r9
mov QWORD PTR [rdi+760], r10
mov QWORD PTR [rdi+768], rdx
mov QWORD PTR [rdi+776], r11
mov r8, QWORD PTR [rdi+3008]
mov r9, QWORD PTR [rdi+3072]
mov r10, r9
shl r9, 32
shr r10, 32
mov r11, QWORD PTR [rdi+3136]
mov r12, QWORD PTR [rdi+3200]
mov r13, r12
shl r12, 32
shr r13, 32
add r8, QWORD PTR [rdi+736]
adc r9, QWORD PTR [rdi+744]
adc r10, QWORD PTR [rdi+752]
adc r11, QWORD PTR [rdi+760]
adc r12, QWORD PTR [rdi+768]
adc r13, QWORD PTR [rdi+776]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov rax, QWORD PTR [rdi+3048]
mov rcx, QWORD PTR [rdi+3112]
mov rdx, QWORD PTR [rdi+3176]
mov r14, QWORD PTR [rdi+3240]
mov r8, rax
shl r8, 48
shr rax, 16
mov r9, rcx
shl r9, 16
shr rcx, 48
mov r10, rdx
shl r10, 48
or r10, rcx
shr rdx, 16
mov r11, r14
shl r11, 16
shr r14, 48
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], rax
mov QWORD PTR [rdi+800], r9
mov QWORD PTR [rdi+808], r10
mov QWORD PTR [rdi+816], rdx
mov QWORD PTR [rdi+824], r11
mov r8, QWORD PTR [rdi+3016]
mov r9, QWORD PTR [rdi+3080]
mov r10, r9
shl r9, 32
shr r10, 32
mov r11, QWORD PTR [rdi+3144]
mov r12, QWORD PTR [rdi+3208]
mov r13, r12
shl r12, 32
shr r13, 32
add r8, QWORD PTR [rdi+784]
adc r9, QWORD PTR [rdi+792]
adc r10, QWORD PTR [rdi+800]
adc r11, QWORD PTR [rdi+808]
adc r12, QWORD PTR [rdi+816]
adc r13, QWORD PTR [rdi+824]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
mov rax, QWORD PTR [rdi+3056]
mov rcx, QWORD PTR [rdi+3120]
mov rdx, QWORD PTR [rdi+3184]
mov r14, QWORD PTR [rdi+3248]
mov r8, rax
shl r8, 48
shr rax, 16
mov r9, rcx
shl r9, 16
shr rcx, 48
mov r10, rdx
shl r10, 48
or r10, rcx
shr rdx, 16
mov r11, r14
shl r11, 16
shr r14, 48
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], rax
mov QWORD PTR [rdi+848], r9
mov QWORD PTR [rdi+856], r10
mov QWORD PTR [rdi+864], rdx
mov QWORD PTR [rdi+872], r11
mov r8, QWORD PTR [rdi+3024]
mov r9, QWORD PTR [rdi+3088]
mov r10, r9
shl r9, 32
shr r10, 32
mov r11, QWORD PTR [rdi+3152]
mov r12, QWORD PTR [rdi+3216]
mov r13, r12
shl r12, 32
shr r13, 32
add r8, QWORD PTR [rdi+832]
adc r9, QWORD PTR [rdi+840]
adc r10, QWORD PTR [rdi+848]
adc r11, QWORD PTR [rdi+856]
adc r12, QWORD PTR [rdi+864]
adc r13, QWORD PTR [rdi+872]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], r9
mov QWORD PTR [rdi+848], r10
mov QWORD PTR [rdi+856], r11
mov QWORD PTR [rdi+864], r12
mov QWORD PTR [rdi+872], r13
movabs rax, -17179869182
mov QWORD PTR [rdi+928], rax
movabs rax, 17179869185
mov QWORD PTR [rdi+936], rax
movabs rax, -17179869184
mov QWORD PTR [rdi+944], rax
movabs rax, 17179869185
mov QWORD PTR [rdi+952], rax
mov eax, 2
mov QWORD PTR [rdi+960], rax
xor eax, eax
mov QWORD PTR [rdi+968], rax
ret
51:
vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm0, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm1, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpaddq ymm29, ymm2, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+32]
vpaddq ymm28, ymm3, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10+32]
vpaddq ymm27, ymm4, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10+32]
vpaddq ymm26, ymm5, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm6, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10+32]
vpaddq ymm24, ymm7, ymm24
vpsrlq ymm23, ymm24, 48
vpsllq ymm22, ymm23, 32
vmovdqu64 ymm21, YMMWORD PTR [r10+96]
vpandq ymm21, ymm24, ymm21
vpsubq ymm31, ymm31, ymm22
vpaddq ymm31, ymm31, ymm23
vpaddq ymm29, ymm29, ymm22
vpaddq ymm29, ymm29, ymm23
vmovdqu64 ymm0, YMMWORD PTR [r10+96]
vpandq ymm0, ymm31, ymm0
vmovdqu64 ymm24, YMMWORD PTR [r10+96]
vpandq ymm24, ymm30, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+96]
vpandq ymm23, ymm29, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+96]
vpandq ymm22, ymm28, ymm22
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm27, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+96]
vpandq ymm19, ymm26, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+96]
vpandq ymm18, ymm25, ymm18
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 48
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 48
vpsrlq ymm27, ymm27, 48
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 48
vpaddq ymm1, ymm24, ymm31
vpaddq ymm2, ymm23, ymm30
vpaddq ymm3, ymm22, ymm29
vpaddq ymm4, ymm20, ymm28
vpaddq ymm5, ymm19, ymm27
vpaddq ymm6, ymm18, ymm26
vpaddq ymm7, ymm21, ymm25
52:
vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm8, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm9, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpaddq ymm29, ymm10, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+32]
vpaddq ymm28, ymm11, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10+32]
vpaddq ymm27, ymm12, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10+32]
vpaddq ymm26, ymm13, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm14, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10+32]
vpaddq ymm24, ymm15, ymm24
vpsrlq ymm23, ymm24, 48
vpsllq ymm22, ymm23, 32
vmovdqu64 ymm21, YMMWORD PTR [r10+96]
vpandq ymm21, ymm24, ymm21
vpsubq ymm31, ymm31, ymm22
vpaddq ymm31, ymm31, ymm23
vpaddq ymm29, ymm29, ymm22
vpaddq ymm29, ymm29, ymm23
vmovdqu64 ymm8, YMMWORD PTR [r10+96]
vpandq ymm8, ymm31, ymm8
vmovdqu64 ymm24, YMMWORD PTR [r10+96]
vpandq ymm24, ymm30, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+96]
vpandq ymm23, ymm29, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+96]
vpandq ymm22, ymm28, ymm22
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm27, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+96]
vpandq ymm19, ymm26, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+96]
vpandq ymm18, ymm25, ymm18
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 48
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 48
vpsrlq ymm27, ymm27, 48
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 48
vpaddq ymm9, ymm24, ymm31
vpaddq ymm10, ymm23, ymm30
vpaddq ymm11, ymm22, ymm29
vpaddq ymm12, ymm20, ymm28
vpaddq ymm13, ymm19, ymm27
vpaddq ymm14, ymm18, ymm26
vpaddq ymm15, ymm21, ymm25
jmp 54f
53:
vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm0, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm1, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpaddq ymm29, ymm2, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+32]
vpaddq ymm28, ymm3, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10+32]
vpaddq ymm27, ymm4, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10+32]
vpaddq ymm26, ymm5, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm6, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10+32]
vpaddq ymm24, ymm7, ymm24
vpsrlq ymm23, ymm24, 48
vpsllq ymm22, ymm23, 32
vmovdqu64 ymm21, YMMWORD PTR [r10+96]
vpandq ymm21, ymm24, ymm21
vpsubq ymm31, ymm31, ymm22
vpaddq ymm31, ymm31, ymm23
vpaddq ymm29, ymm29, ymm22
vpaddq ymm29, ymm29, ymm23
vmovdqu64 ymm0, YMMWORD PTR [r10+96]
vpandq ymm0, ymm31, ymm0
vmovdqu64 ymm24, YMMWORD PTR [r10+96]
vpandq ymm24, ymm30, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+96]
vpandq ymm23, ymm29, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+96]
vpandq ymm22, ymm28, ymm22
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm27, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+96]
vpandq ymm19, ymm26, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+96]
vpandq ymm18, ymm25, ymm18
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 48
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 48
vpsrlq ymm27, ymm27, 48
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 48
vpaddq ymm1, ymm24, ymm31
vpaddq ymm2, ymm23, ymm30
vpaddq ymm3, ymm22, ymm29
vpaddq ymm4, ymm20, ymm28
vpaddq ymm5, ymm19, ymm27
vpaddq ymm6, ymm18, ymm26
vpaddq ymm7, ymm21, ymm25
54:
.att_syntax prefix
kmovd 8f+40(%rip), %k1
vmovdqu64 9f+96(%rip), %ymm16
vpxorq %ymm17, %ymm17, %ymm17
vmovdqu64 9f+192(%rip), %ymm18
vpmadd52huq %ymm10, %ymm0, %ymm18
vpmadd52huq %ymm9, %ymm1, %ymm18
vmovdqu64 9f+0(%rip), %ymm19
vmovdqu64 9f+32(%rip), %ymm20
vmovdqu64 9f+256(%rip), %ymm21
vpmadd52huq %ymm15, %ymm6, %ymm20
vpmadd52huq %ymm15, %ymm4, %ymm16
vmovdqu64 9f+288(%rip), %ymm22
vpmadd52huq %ymm14, %ymm7, %ymm20
vmovdqa64 %ymm17, %ymm23
vpmadd52luq %ymm15, %ymm4, %ymm23
vpmadd52huq %ymm15, %ymm7, %ymm19
vmovdqu64 9f+64(%rip), %ymm24
vpmadd52huq %ymm12, %ymm7, %ymm16
vpsllq $4, %ymm20, %ymm20
vpmadd52luq %ymm14, %ymm5, %ymm23
vpmadd52huq %ymm14, %ymm5, %ymm16
vpsllq $4, %ymm19, %ymm19
vpmadd52luq %ymm15, %ymm7, %ymm20
vpmadd52huq %ymm13, %ymm6, %ymm16
vpmadd52huq %ymm14, %ymm6, %ymm24
vpmadd52luq %ymm13, %ymm6, %ymm23
vpmadd52huq %ymm15, %ymm5, %ymm24
vpmadd52huq %ymm8, %ymm1, %ymm22
vpmadd52huq %ymm13, %ymm7, %ymm24
vmovdqu64 9f+128(%rip), %ymm25
vpmadd52luq %ymm12, %ymm7, %ymm23
vpsllq $4, %ymm24, %ymm24
vmovdqu64 9f+160(%rip), %ymm26
vpmadd52huq %ymm9, %ymm0, %ymm22
vpsllq $4, %ymm16, %ymm16
vpaddq %ymm15, %ymm11, %ymm27
vpsraq $20, %ymm19, %ymm28
vpaddq %ymm7, %ymm3, %ymm29
vpsllq $4, %ymm22, %ymm22
vpmadd52luq %ymm15, %ymm6, %ymm24
vpmadd52luq %ymm10, %ymm0, %ymm22
vmovdqu64 9f+224(%rip), %ymm30
vpmadd52luq %ymm13, %ymm7, %ymm16
vpmadd52luq %ymm14, %ymm7, %ymm24
vpaddq %ymm6, %ymm2, %ymm7
vpmadd52luq %ymm27, %ymm29, %ymm21
vpmadd52huq %ymm11, %ymm3, %ymm26
vpmadd52huq %ymm8, %ymm2, %ymm18
vpmadd52luq %ymm15, %ymm5, %ymm16
vpmadd52huq %ymm27, %ymm29, %ymm25
vmovdqa64 %ymm25, %ymm15
vmovdqa64 %ymm21, %ymm31
vpmadd52huq %ymm27, %ymm7, %ymm28
vpmadd52luq %ymm12, %ymm6, %ymm31
vpmadd52huq %ymm11, %ymm2, %ymm30
vpmadd52luq %ymm14, %ymm6, %ymm16
vpsllq $4, %ymm18, %ymm18
vpmadd52luq %ymm11, %ymm0, %ymm18
vpmadd52huq %ymm10, %ymm3, %ymm30
vpmadd52huq %ymm12, %ymm6, %ymm15
vpaddq %ymm14, %ymm10, %ymm6
vpmadd52huq %ymm6, %ymm29, %ymm28
vpmadd52huq %ymm14, %ymm4, %ymm15
vpmadd52luq %ymm9, %ymm2, %ymm18
vpmadd52luq %ymm14, %ymm4, %ymm31
vmovdqa64 %ymm20, %ymm14
vpmadd52luq %ymm11, %ymm3, %ymm14
vpmadd52luq %ymm13, %ymm5, %ymm31
vpsubq %ymm14, %ymm31, %ymm31
vmovdqa64 %ymm28, %ymm14
vpmadd52huq %ymm13, %ymm4, %ymm14
vpmadd52huq %ymm12, %ymm5, %ymm14
vpsubq %ymm30, %ymm14, %ymm30
vpsllq $4, %ymm30, %ymm30
vpaddq %ymm30, %ymm31, %ymm30
vpsubq %ymm19, %ymm23, %ymm23
vpaddq %ymm5, %ymm1, %ymm14
vpmadd52luq %ymm6, %ymm14, %ymm17
vpaddq %ymm12, %ymm8, %ymm31
vpmadd52luq %ymm31, %ymm7, %ymm21
vpmadd52huq %ymm31, %ymm14, %ymm28
vpmadd52huq %ymm13, %ymm5, %ymm15
vpsubq %ymm26, %ymm15, %ymm26
vpaddq %ymm4, %ymm0, %ymm15
vpmadd52luq %ymm6, %ymm15, %ymm21
vpsllq $4, %ymm26, %ymm26
vpmadd52huq %ymm6, %ymm15, %ymm25
vpmadd52luq %ymm27, %ymm15, %ymm17
vpmadd52huq %ymm31, %ymm7, %ymm25
vpaddq %ymm26, %ymm23, %ymm23
vpaddq %ymm13, %ymm9, %ymm26
vpmadd52huq %ymm26, %ymm15, %ymm28
vpmadd52luq %ymm26, %ymm14, %ymm21
vpsllq $4, %ymm28, %ymm28
vpaddq %ymm28, %ymm21, %ymm21
vpaddq %ymm16, %ymm21, %ymm21
vpmadd52luq %ymm9, %ymm1, %ymm22
vpmadd52luq %ymm8, %ymm2, %ymm22
vpaddq %ymm22, %ymm30, %ymm22
vpsubq %ymm22, %ymm21, %ymm21
vmovdqu64 %ymm22, -96(%rsp)
vmovdqu64 9f+416(%rip), %ymm22
vpmadd52huq %ymm27, %ymm15, %ymm22
vmovdqa64 %ymm20, %ymm28
vpmadd52luq %ymm26, %ymm29, %ymm28
vmovdqu64 %ymm21, -64(%rsp)
vmovdqu64 9f+448(%rip), %ymm21
vpmadd52huq %ymm10, %ymm1, %ymm21
vpmadd52luq %ymm27, %ymm14, %ymm28
vpmadd52luq %ymm31, %ymm29, %ymm17
vpmadd52huq %ymm26, %ymm14, %ymm25
vpmadd52huq %ymm8, %ymm3, %ymm21
vpmadd52luq %ymm8, %ymm3, %ymm18
vpmadd52luq %ymm26, %ymm7, %ymm17
vpmadd52luq %ymm10, %ymm1, %ymm18
vpaddq %ymm18, %ymm23, %ymm18
vmovdqu64 %ymm18, -32(%rsp)
vpmadd52huq %ymm6, %ymm14, %ymm22
vpsllq $4, %ymm25, %ymm25
vpmadd52luq %ymm6, %ymm7, %ymm28
vpaddq %ymm25, %ymm17, %ymm17
vpsraq $20, %ymm20, %ymm25
vpaddq %ymm24, %ymm17, %ymm17
vpsubq %ymm18, %ymm17, %ymm17
vpmadd52huq %ymm9, %ymm2, %ymm21
vmovdqa64 %ymm19, %ymm18
vpmadd52luq %ymm6, %ymm29, %ymm18
vpmadd52huq %ymm26, %ymm29, %ymm25
vpmadd52huq %ymm27, %ymm14, %ymm25
vpmadd52luq %ymm27, %ymm7, %ymm18
vpmadd52huq %ymm6, %ymm7, %ymm25
vmovdqa64 %ymm16, %ymm6
vpmadd52luq %ymm11, %ymm1, %ymm6
vpmadd52huq %ymm26, %ymm7, %ymm22
vpmadd52huq %ymm11, %ymm0, %ymm21
vpsraq $32, %ymm17, %ymm27
vpbroadcastq 8f+32(%rip), %ymm7
vpmadd52luq %ymm7, %ymm20, %ymm28
vpmadd52luq %ymm9, %ymm3, %ymm6
vpmadd52luq %ymm7, %ymm19, %ymm18
vmovdqa64 %ymm18, %ymm7
vpmadd52luq %ymm10, %ymm2, %ymm6
vpsubq %ymm20, %ymm16, %ymm20
vpmadd52huq %ymm31, %ymm29, %ymm22
vpmadd52luq %ymm12, %ymm5, %ymm7
vpsubq %ymm19, %ymm24, %ymm19
vpsubq %ymm21, %ymm22, %ymm21
vmovdqu64 9f+352(%rip), %ymm29
vpmadd52huq %ymm8, %ymm0, %ymm29
vmovdqa64 %ymm28, %ymm5
vpmadd52luq %ymm12, %ymm4, %ymm5
vpsllq $4, %ymm21, %ymm21
vpaddq %ymm19, %ymm27, %ymm19
vpmadd52luq %ymm13, %ymm4, %ymm7
vpsrlq $16, %ymm19, %ymm27
vpsubq %ymm6, %ymm5, %ymm5
vpaddq %ymm27, %ymm21, %ymm21
vmovdqu64 -64(%rsp), %ymm6
vpsraq $32, %ymm6, %ymm13
vpaddq %ymm20, %ymm13, %ymm13
vpmadd52luq %ymm31, %ymm14, %ymm18
vmovdqu64 9f+320(%rip), %ymm14
vpmadd52huq %ymm11, %ymm1, %ymm14
vpsllq $4, %ymm29, %ymm20
vpaddq %ymm21, %ymm5, %ymm21
vmovdqa64 %ymm24, %ymm5
vmovdqu64 8f(%rip), %ymm29
vpmadd52huq %ymm9, %ymm3, %ymm14
vpshufb %ymm29, %ymm19, %ymm17{{%k1}}
vpmadd52luq %ymm10, %ymm3, %ymm5
vpaddq %ymm27, %ymm30, %ymm19
vmovdqa64 %ymm25, %ymm3
vpmadd52luq %ymm31, %ymm15, %ymm28
vpmadd52huq %ymm12, %ymm4, %ymm3
vpmadd52luq %ymm9, %ymm0, %ymm20
vmovdqa64 %ymm21, %ymm4
vpmadd52luq %ymm8, %ymm0, %ymm4
vpmadd52huq %ymm31, %ymm15, %ymm25
vpmadd52huq %ymm10, %ymm2, %ymm14
vpsubq %ymm14, %ymm3, %ymm27
vpsllq $4, %ymm22, %ymm22
vpshrdq $16, 9f+704(%rip), %ymm13, %ymm31
vpaddq %ymm22, %ymm28, %ymm22
vpsraq $32, %ymm4, %ymm28
vpsllq $4, %ymm27, %ymm27
vpsubq %ymm16, %ymm30, %ymm0
vpmadd52luq %ymm11, %ymm2, %ymm5
vpaddq %ymm19, %ymm22, %ymm16
vpsubq %ymm24, %ymm23, %ymm19
vpsubq %ymm5, %ymm7, %ymm22
vpsubq %ymm4, %ymm16, %ymm24
vpaddq %ymm31, %ymm17, %ymm16
vpaddq %ymm27, %ymm22, %ymm17
vpaddq -32(%rsp), %ymm17, %ymm22
vpsraq $32, %ymm22, %ymm31
vpshufb %ymm29, %ymm13, %ymm6{{%k1}}
vpsraq $32, %ymm24, %ymm27
vpsubq %ymm21, %ymm28, %ymm2
vpmadd52luq %ymm26, %ymm15, %ymm18
vpaddq %ymm0, %ymm27, %ymm0
vpshufb %ymm29, %ymm0, %ymm24{{%k1}}
vpshufb %ymm29, %ymm2, %ymm4{{%k1}}
vpaddq 9f+480(%rip), %ymm4, %ymm27
vpsubq %ymm23, %ymm17, %ymm26
vpsllq $4, %ymm25, %ymm25
vpmadd52luq %ymm8, %ymm1, %ymm20
vpaddq %ymm20, %ymm17, %ymm28
vpaddq %ymm26, %ymm31, %ymm1
vpaddq -96(%rsp), %ymm21, %ymm26
vpsraq $32, %ymm26, %ymm20
vpsubq %ymm30, %ymm21, %ymm21
vpshufb %ymm29, %ymm1, %ymm22{{%k1}}
vpaddq %ymm21, %ymm20, %ymm3
vpaddq %ymm25, %ymm18, %ymm18
vpaddq 9f+384(%rip), %ymm18, %ymm18
vpaddq %ymm23, %ymm18, %ymm18
vpsubq %ymm28, %ymm18, %ymm23
vpsraq $32, %ymm23, %ymm18
vpshrdq $16, 9f+608(%rip), %ymm1, %ymm20
vpaddq %ymm20, %ymm24, %ymm20
vpsraq $32, %ymm28, %ymm21
vpsubq %ymm17, %ymm21, %ymm1
vpshufb %ymm29, %ymm3, %ymm26{{%k1}}
vpshrdq $16, 9f+576(%rip), %ymm3, %ymm17
vpshrdq $16, 9f+544(%rip), %ymm1, %ymm21
vpaddq %ymm21, %ymm26, %ymm26
vpaddq %ymm19, %ymm18, %ymm3
vpshrdq $16, 9f+672(%rip), %ymm3, %ymm18
vpshufb %ymm29, %ymm1, %ymm28{{%k1}}
vpshufb %ymm29, %ymm3, %ymm23{{%k1}}
vpshrdq $16, 9f+512(%rip), %ymm2, %ymm19
vpaddq %ymm19, %ymm28, %ymm29
vpaddq %ymm17, %ymm22, %ymm21
vpaddq %ymm18, %ymm6, %ymm18
vpshrdq $16, 9f+640(%rip), %ymm0, %ymm17
vpaddq %ymm17, %ymm23, %ymm23
vmovdqa64 %ymm27, %ymm0
vmovdqa64 %ymm29, %ymm1
vmovdqa64 %ymm26, %ymm2
vmovdqa64 %ymm21, %ymm3
vmovdqa64 %ymm20, %ymm4
vmovdqa64 %ymm23, %ymm5
vmovdqa64 %ymm18, %ymm6
vmovdqa64 %ymm16, %ymm7
ret
.p2align 5
8:
.quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
.quad 0x100000000
.long 0xf0f0f0f0
.long 0
.p2align 5
9:
.quad 0xff64fff700000000, 0xff64fff700000000, 0xff64fff700000000, 0xff64fff700000000
.quad 0xff29ffe9ffff0000, 0xff29ffe9ffff0000, 0xff29ffe9ffff0000, 0xff29ffe9ffff0000
.quad 0xff6afff700000025, 0xff6afff700000025, 0xff6afff700000025, 0xff6afff700000025
.quad 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8
.quad 0xfee9ff9cffea025e, 0xfee9ff9cffea025e, 0xfee9ff9cffea025e, 0xfee9ff9cffea025e
.quad 0x1ffaeffea023f, 0x1ffaeffea023f, 0x1ffaeffea023f, 0x1ffaeffea023f
.quad 0xffccffea00c4, 0xffccffea00c4, 0xffccffea00c4, 0xffccffea00c4
.quad 0xffe0fff801d2, 0xffe0fff801d2, 0xffe0fff801d2, 0xffe0fff801d2
.quad 0xe870050000001700, 0xe870050000001700, 0xe870050000001700, 0xe870050000001700
.quad 0xff74fff700a0, 0xff74fff700a0, 0xff74fff700a0, 0xff74fff700a0
.quad 0x38ff32ffe9ffca, 0x38ff32ffe9ffca, 0x38ff32ffe9ffca, 0x38ff32ffe9ffca
.quad 0xffc900000040, 0xffc900000040, 0xffc900000040, 0xffc900000040
.quad 0x87001601a00, 0x87001601a00, 0x87001601a00, 0x87001601a00
.quad 0xffbbfff20001024c, 0xffbbfff20001024c, 0xffbbfff20001024c, 0xffbbfff20001024c
.quad 0xfff800000175, 0xfff800000175, 0xfff800000175, 0xfff800000175
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.intel_syntax noprefix
55:
vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm0, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm1, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpaddq ymm29, ymm2, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+32]
vpaddq ymm28, ymm3, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10+32]
vpaddq ymm27, ymm4, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10+32]
vpaddq ymm26, ymm5, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm6, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10+32]
vpaddq ymm24, ymm7, ymm24
vpsrlq ymm23, ymm24, 48
vpsllq ymm22, ymm23, 32
vmovdqu64 ymm21, YMMWORD PTR [r10+96]
vpandq ymm21, ymm24, ymm21
vpsubq ymm31, ymm31, ymm22
vpaddq ymm31, ymm31, ymm23
vpaddq ymm29, ymm29, ymm22
vpaddq ymm29, ymm29, ymm23
vmovdqu64 ymm0, YMMWORD PTR [r10+96]
vpandq ymm0, ymm31, ymm0
vmovdqu64 ymm24, YMMWORD PTR [r10+96]
vpandq ymm24, ymm30, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+96]
vpandq ymm23, ymm29, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+96]
vpandq ymm22, ymm28, ymm22
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm27, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+96]
vpandq ymm19, ymm26, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+96]
vpandq ymm18, ymm25, ymm18
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 48
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 48
vpsrlq ymm27, ymm27, 48
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 48
vpaddq ymm1, ymm24, ymm31
vpaddq ymm2, ymm23, ymm30
vpaddq ymm3, ymm22, ymm29
vpaddq ymm4, ymm20, ymm28
vpaddq ymm5, ymm19, ymm27
vpaddq ymm6, ymm18, ymm26
vpaddq ymm7, ymm21, ymm25
ret"#,
    )
}
