#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_ecdh_proto() {
    core::arch::naked_asm!(
        r#"mov rax, 21474770420889
mov qword ptr [rdi+20800], rax
mov rax, 21474770420889
mov qword ptr [rdi+20808], rax
mov rax, 21474770420889
mov qword ptr [rdi+20816], rax
mov rax, 21474770420889
mov qword ptr [rdi+20824], rax
mov rax, 15045402493565
mov qword ptr [rdi+20832], rax
mov rax, 15045402493565
mov qword ptr [rdi+20840], rax
mov rax, 15045402493565
mov qword ptr [rdi+20848], rax
mov rax, 15045402493565
mov qword ptr [rdi+20856], rax
mov rax, 13086696144269
mov qword ptr [rdi+20864], rax
mov rax, 13086696144269
mov qword ptr [rdi+20872], rax
mov rax, 13086696144269
mov qword ptr [rdi+20880], rax
mov rax, 13086696144269
mov qword ptr [rdi+20888], rax
mov rax, 21805481853209
mov qword ptr [rdi+20896], rax
mov rax, 21805481853209
mov qword ptr [rdi+20904], rax
mov rax, 21805481853209
mov qword ptr [rdi+20912], rax
mov rax, 21805481853209
mov qword ptr [rdi+20920], rax
mov rax, 22011640283685
mov qword ptr [rdi+20928], rax
mov rax, 22011640283685
mov qword ptr [rdi+20936], rax
mov rax, 22011640283685
mov qword ptr [rdi+20944], rax
mov rax, 22011640283685
mov qword ptr [rdi+20952], rax
mov rax, 30532855398847
mov qword ptr [rdi+20960], rax
mov rax, 30532855398847
mov qword ptr [rdi+20968], rax
mov rax, 30532855398847
mov qword ptr [rdi+20976], rax
mov rax, 30532855398847
mov qword ptr [rdi+20984], rax
mov rax, 13198367392419
mov qword ptr [rdi+20992], rax
mov rax, 13198367392419
mov qword ptr [rdi+21000], rax
mov rax, 13198367392419
mov qword ptr [rdi+21008], rax
mov rax, 13198367392419
mov qword ptr [rdi+21016], rax
mov rax, 56589733177851924
mov qword ptr [rdi+21024], rax
mov rax, 56589733177851924
mov qword ptr [rdi+21032], rax
mov rax, 56589733177851924
mov qword ptr [rdi+21040], rax
mov rax, 56589733177851924
mov qword ptr [rdi+21048], rax
mov rax, 42236030053515280
mov qword ptr [rdi+21056], rax
mov rax, 42236030053515280
mov qword ptr [rdi+21064], rax
mov rax, 42236030053515280
mov qword ptr [rdi+21072], rax
mov rax, 42236030053515280
mov qword ptr [rdi+21080], rax
mov rax, 18370738189521453088
mov qword ptr [rdi+21088], rax
mov rax, 18370738189521453088
mov qword ptr [rdi+21096], rax
mov rax, 18370738189521453088
mov qword ptr [rdi+21104], rax
mov rax, 18370738189521453088
mov qword ptr [rdi+21112], rax
mov rax, 18385092115982975002
mov qword ptr [rdi+21120], rax
mov rax, 18385092115982975002
mov qword ptr [rdi+21128], rax
mov rax, 18385092115982975002
mov qword ptr [rdi+21136], rax
mov rax, 18385092115982975002
mov qword ptr [rdi+21144], rax
mov rax, 18351873743699050537
mov qword ptr [rdi+21152], rax
mov rax, 18351873743699050537
mov qword ptr [rdi+21160], rax
mov rax, 18351873743699050537
mov qword ptr [rdi+21168], rax
mov rax, 18351873743699050537
mov qword ptr [rdi+21176], rax
mov rax, 18371013969100931104
mov qword ptr [rdi+21184], rax
mov rax, 18371013969100931104
mov qword ptr [rdi+21192], rax
mov rax, 18371013969100931104
mov qword ptr [rdi+21200], rax
mov rax, 18371013969100931104
mov qword ptr [rdi+21208], rax
mov rax, 18342580671421087744
mov qword ptr [rdi+21216], rax
mov rax, 18342580671421087744
mov qword ptr [rdi+21224], rax
mov rax, 18342580671421087744
mov qword ptr [rdi+21232], rax
mov rax, 18342580671421087744
mov qword ptr [rdi+21240], rax
mov rax, 18366505971427049472
mov qword ptr [rdi+21248], rax
mov rax, 18366505971427049472
mov qword ptr [rdi+21256], rax
mov rax, 18366505971427049472
mov qword ptr [rdi+21264], rax
mov rax, 18366505971427049472
mov qword ptr [rdi+21272], rax
mov rax, 21865611658278
mov qword ptr [rdi+21280], rax
mov rax, 21865611658278
mov qword ptr [rdi+21288], rax
mov rax, 21865611658278
mov qword ptr [rdi+21296], rax
mov rax, 21865611658278
mov qword ptr [rdi+21304], rax
mov rax, 13692489367708
mov qword ptr [rdi+21312], rax
mov rax, 13692489367708
mov qword ptr [rdi+21320], rax
mov rax, 13692489367708
mov qword ptr [rdi+21328], rax
mov rax, 13692489367708
mov qword ptr [rdi+21336], rax
mov rax, 13176892030050
mov qword ptr [rdi+21344], rax
mov rax, 13176892030050
mov qword ptr [rdi+21352], rax
mov rax, 13176892030050
mov qword ptr [rdi+21360], rax
mov rax, 13176892030050
mov qword ptr [rdi+21368], rax
mov rax, 21947215773754
mov qword ptr [rdi+21376], rax
mov rax, 21947215773754
mov qword ptr [rdi+21384], rax
mov rax, 21947215773754
mov qword ptr [rdi+21392], rax
mov rax, 21947215773754
mov qword ptr [rdi+21400], rax
mov rax, 22003050348679
mov qword ptr [rdi+21408], rax
mov rax, 22003050348679
mov qword ptr [rdi+21416], rax
mov rax, 22003050348679
mov qword ptr [rdi+21424], rax
mov rax, 22003050348679
mov qword ptr [rdi+21432], rax
mov rax, 30678884286573
mov qword ptr [rdi+21440], rax
mov rax, 30678884286573
mov qword ptr [rdi+21448], rax
mov rax, 30678884286573
mov qword ptr [rdi+21456], rax
mov rax, 30678884286573
mov qword ptr [rdi+21464], rax
mov rax, 13164007653551
mov qword ptr [rdi+21472], rax
mov rax, 13164007653551
mov qword ptr [rdi+21480], rax
mov rax, 13164007653551
mov qword ptr [rdi+21488], rax
mov rax, 13164007653551
mov qword ptr [rdi+21496], rax
mov rax, 15212860061777930
mov qword ptr [rdi+21504], rax
mov rax, 15212860061777930
mov qword ptr [rdi+21512], rax
mov rax, 15212860061777930
mov qword ptr [rdi+21520], rax
mov rax, 15212860061777930
mov qword ptr [rdi+21528], rax
mov rax, 10991147996676104
mov qword ptr [rdi+21536], rax
mov rax, 10991147996676104
mov qword ptr [rdi+21544], rax
mov rax, 10991147996676104
mov qword ptr [rdi+21552], rax
mov rax, 10991147996676104
mov qword ptr [rdi+21560], rax
mov rax, 18426187909528354832
mov qword ptr [rdi+21568], rax
mov rax, 18426187909528354832
mov qword ptr [rdi+21576], rax
mov rax, 18426187909528354832
mov qword ptr [rdi+21584], rax
mov rax, 18426187909528354832
mov qword ptr [rdi+21592], rax
mov rax, 18430409690312605709
mov qword ptr [rdi+21600], rax
mov rax, 18430409690312605709
mov qword ptr [rdi+21608], rax
mov rax, 18430409690312605709
mov qword ptr [rdi+21616], rax
mov rax, 18430409690312605709
mov qword ptr [rdi+21624], rax
mov rax, 18421116639509479444
mov qword ptr [rdi+21632], rax
mov rax, 18421116639509479444
mov qword ptr [rdi+21640], rax
mov rax, 18421116639509479444
mov qword ptr [rdi+21648], rax
mov rax, 18421116639509479444
mov qword ptr [rdi+21656], rax
mov rax, 18426746117568856080
mov qword ptr [rdi+21664], rax
mov rax, 18426746117568856080
mov qword ptr [rdi+21672], rax
mov rax, 18426746117568856080
mov qword ptr [rdi+21680], rax
mov rax, 18426746117568856080
mov qword ptr [rdi+21688], rax
mov rax, 18418578966672572416
mov qword ptr [rdi+21696], rax
mov rax, 18418578966672572416
mov qword ptr [rdi+21704], rax
mov rax, 18418578966672572416
mov qword ptr [rdi+21712], rax
mov rax, 18418578966672572416
mov qword ptr [rdi+21720], rax
mov rax, 18425615819615502336
mov qword ptr [rdi+21728], rax
mov rax, 18425615819615502336
mov qword ptr [rdi+21736], rax
mov rax, 18425615819615502336
mov qword ptr [rdi+21744], rax
mov rax, 18425615819615502336
mov qword ptr [rdi+21752], rax
mov rax, 32567663272289
mov qword ptr [rdi+21760], rax
mov rax, 32567663272289
mov qword ptr [rdi+21768], rax
mov rax, 32567663272289
mov qword ptr [rdi+21776], rax
mov rax, 32567663272289
mov qword ptr [rdi+21784], rax
mov rax, 60742648727681
mov qword ptr [rdi+21792], rax
mov rax, 60742648727681
mov qword ptr [rdi+21800], rax
mov rax, 60742648727681
mov qword ptr [rdi+21808], rax
mov rax, 60742648727681
mov qword ptr [rdi+21816], rax
mov rax, 4294967296
mov qword ptr [rdi+21824], rax
mov rax, 4294967296
mov qword ptr [rdi+21832], rax
mov rax, 4294967296
mov qword ptr [rdi+21840], rax
mov rax, 4294967296
mov qword ptr [rdi+21848], rax
mov rax, 4294967295
mov qword ptr [rdi+21856], rax
mov rax, 4294967295
mov qword ptr [rdi+21864], rax
mov rax, 4294967295
mov qword ptr [rdi+21872], rax
mov rax, 4294967295
mov qword ptr [rdi+21880], rax
mov rax, 18390835310417737050
mov qword ptr [rdi+21888], rax
mov rax, 18390835310417737050
mov qword ptr [rdi+21896], rax
mov rax, 18390835310417737050
mov qword ptr [rdi+21904], rax
mov rax, 18390835310417737050
mov qword ptr [rdi+21912], rax
mov rax, 18405699354804522867
mov qword ptr [rdi+21920], rax
mov rax, 18405699354804522867
mov qword ptr [rdi+21928], rax
mov rax, 18405699354804522867
mov qword ptr [rdi+21936], rax
mov rax, 18405699354804522867
mov qword ptr [rdi+21944], rax
mov rax, 18387795028825538560
mov qword ptr [rdi+21952], rax
mov rax, 18387795028825538560
mov qword ptr [rdi+21960], rax
mov rax, 18387795028825538560
mov qword ptr [rdi+21968], rax
mov rax, 18387795028825538560
mov qword ptr [rdi+21976], rax
mov rax, 18404038476520030208
mov qword ptr [rdi+21984], rax
mov rax, 18404038476520030208
mov qword ptr [rdi+21992], rax
mov rax, 18404038476520030208
mov qword ptr [rdi+22000], rax
mov rax, 18404038476520030208
mov qword ptr [rdi+22008], rax
mov rax, 104097543797217
mov qword ptr [rdi+22016], rax
mov rax, 104097543797217
mov qword ptr [rdi+22024], rax
mov rax, 104097543797217
mov qword ptr [rdi+22032], rax
mov rax, 104097543797217
mov qword ptr [rdi+22040], rax
mov rax, 15679581496969552
mov qword ptr [rdi+22048], rax
mov rax, 15679581496969552
mov qword ptr [rdi+22056], rax
mov rax, 15679581496969552
mov qword ptr [rdi+22064], rax
mov rax, 15679581496969552
mov qword ptr [rdi+22072], rax
mov rax, 44567833527335
mov qword ptr [rdi+22080], rax
mov rax, 44567833527335
mov qword ptr [rdi+22088], rax
mov rax, 44567833527335
mov qword ptr [rdi+22096], rax
mov rax, 44567833527335
mov qword ptr [rdi+22104], rax
mov rax, 401146255773922
mov qword ptr [rdi+22112], rax
mov rax, 401146255773922
mov qword ptr [rdi+22120], rax
mov rax, 401146255773922
mov qword ptr [rdi+22128], rax
mov rax, 401146255773922
mov qword ptr [rdi+22136], rax
mov rax, 0
mov qword ptr [rdi+22144], rax
mov rax, 0
mov qword ptr [rdi+22152], rax
mov rax, 0
mov qword ptr [rdi+22160], rax
mov rax, 0
mov qword ptr [rdi+22168], rax
mov rax, 126056608311610
mov qword ptr [rdi+22176], rax
mov rax, 126056608311610
mov qword ptr [rdi+22184], rax
mov rax, 126056608311610
mov qword ptr [rdi+22192], rax
mov rax, 126056608311610
mov qword ptr [rdi+22200], rax
mov rax, 16943019951481
mov qword ptr [rdi+22208], rax
mov rax, 16943019951481
mov qword ptr [rdi+22216], rax
mov rax, 16943019951481
mov qword ptr [rdi+22224], rax
mov rax, 16943019951481
mov qword ptr [rdi+22232], rax
mov rax, 125193742604047
mov qword ptr [rdi+22240], rax
mov rax, 125193742604047
mov qword ptr [rdi+22248], rax
mov rax, 125193742604047
mov qword ptr [rdi+22256], rax
mov rax, 125193742604047
mov qword ptr [rdi+22264], rax
mov rax, 18427933379319125050
mov qword ptr [rdi+22272], rax
mov rax, 18427933379319125050
mov qword ptr [rdi+22280], rax
mov rax, 18427933379319125050
mov qword ptr [rdi+22288], rax
mov rax, 18427933379319125050
mov qword ptr [rdi+22296], rax
mov rax, 18370010445432778014
mov qword ptr [rdi+22304], rax
mov rax, 18370010445432778014
mov qword ptr [rdi+22312], rax
mov rax, 18370010445432778014
mov qword ptr [rdi+22320], rax
mov rax, 18370010445432778014
mov qword ptr [rdi+22328], rax
mov rax, 357576752317856
mov qword ptr [rdi+22336], rax
mov rax, 357576752317856
mov qword ptr [rdi+22344], rax
mov rax, 357576752317856
mov qword ptr [rdi+22352], rax
mov rax, 357576752317856
mov qword ptr [rdi+22360], rax
mov rax, 16781802678167625568
mov qword ptr [rdi+22368], rax
mov rax, 16781802678167625568
mov qword ptr [rdi+22376], rax
mov rax, 16781802678167625568
mov qword ptr [rdi+22384], rax
mov rax, 16781802678167625568
mov qword ptr [rdi+22392], rax
mov rax, 844437815033853
mov qword ptr [rdi+22400], rax
mov rax, 844437815033853
mov qword ptr [rdi+22408], rax
mov rax, 844437815033853
mov qword ptr [rdi+22416], rax
mov rax, 844437815033853
mov qword ptr [rdi+22424], rax
mov rax, 844424930131965
mov qword ptr [rdi+22432], rax
mov rax, 844424930131965
mov qword ptr [rdi+22440], rax
mov rax, 844424930131965
mov qword ptr [rdi+22448], rax
mov rax, 844424930131965
mov qword ptr [rdi+22456], rax
mov rax, 1125887021940730
mov qword ptr [rdi+22464], rax
mov rax, 1125887021940730
mov qword ptr [rdi+22472], rax
mov rax, 1125887021940730
mov qword ptr [rdi+22480], rax
mov rax, 1125887021940730
mov qword ptr [rdi+22488], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22496], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22504], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22512], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22520], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22528], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22536], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22544], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22552], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22560], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22568], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22576], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22584], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22592], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22600], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22608], rax
mov rax, 1125899906842620
mov qword ptr [rdi+22616], rax
mov rax, 844424930131964
mov qword ptr [rdi+22624], rax
mov rax, 844424930131964
mov qword ptr [rdi+22632], rax
mov rax, 844424930131964
mov qword ptr [rdi+22640], rax
mov rax, 844424930131964
mov qword ptr [rdi+22648], rax
mov rax, 562958543355902
mov qword ptr [rdi+22656], rax
mov rax, 562958543355902
mov qword ptr [rdi+22664], rax
mov rax, 562958543355902
mov qword ptr [rdi+22672], rax
mov rax, 562958543355902
mov qword ptr [rdi+22680], rax
mov rax, 562949953421310
mov qword ptr [rdi+22688], rax
mov rax, 562949953421310
mov qword ptr [rdi+22696], rax
mov rax, 562949953421310
mov qword ptr [rdi+22704], rax
mov rax, 562949953421310
mov qword ptr [rdi+22712], rax
mov rax, 844416340197372
mov qword ptr [rdi+22720], rax
mov rax, 844416340197372
mov qword ptr [rdi+22728], rax
mov rax, 844416340197372
mov qword ptr [rdi+22736], rax
mov rax, 844416340197372
mov qword ptr [rdi+22744], rax
mov rax, 844424930131965
mov qword ptr [rdi+22752], rax
mov rax, 844424930131965
mov qword ptr [rdi+22760], rax
mov rax, 844424930131965
mov qword ptr [rdi+22768], rax
mov rax, 844424930131965
mov qword ptr [rdi+22776], rax
mov rax, 844424930131965
mov qword ptr [rdi+22784], rax
mov rax, 844424930131965
mov qword ptr [rdi+22792], rax
mov rax, 844424930131965
mov qword ptr [rdi+22800], rax
mov rax, 844424930131965
mov qword ptr [rdi+22808], rax
mov rax, 844424930131965
mov qword ptr [rdi+22816], rax
mov rax, 844424930131965
mov qword ptr [rdi+22824], rax
mov rax, 844424930131965
mov qword ptr [rdi+22832], rax
mov rax, 844424930131965
mov qword ptr [rdi+22840], rax
mov rax, 844424930131965
mov qword ptr [rdi+22848], rax
mov rax, 844424930131965
mov qword ptr [rdi+22856], rax
mov rax, 844424930131965
mov qword ptr [rdi+22864], rax
mov rax, 844424930131965
mov qword ptr [rdi+22872], rax
mov rax, 562949953421309
mov qword ptr [rdi+22880], rax
mov rax, 562949953421309
mov qword ptr [rdi+22888], rax
mov rax, 562949953421309
mov qword ptr [rdi+22896], rax
mov rax, 562949953421309
mov qword ptr [rdi+22904], rax
mov rax, 18446744073709551615
mov qword ptr [rdi+22912], rax
mov rax, 0
mov qword ptr [rdi+22920], rax
mov rax, 0
mov qword ptr [rdi+22928], rax
mov rax, 0
mov qword ptr [rdi+22936], rax
mov rax, 0
mov qword ptr [rdi+22944], rax
mov rax, 18446744073709551615
mov qword ptr [rdi+22952], rax
mov rax, 0
mov qword ptr [rdi+22960], rax
mov rax, 0
mov qword ptr [rdi+22968], rax
mov rax, 0
mov qword ptr [rdi+22976], rax
mov rax, 0
mov qword ptr [rdi+22984], rax
mov rax, 18446744073709551615
mov qword ptr [rdi+22992], rax
mov rax, 0
mov qword ptr [rdi+23000], rax
mov rax, 0
mov qword ptr [rdi+23008], rax
mov rax, 18446744073709551615
mov qword ptr [rdi+23016], rax
mov rax, 18446744073709551615
mov qword ptr [rdi+23024], rax
mov rax, 0
mov qword ptr [rdi+23032], rax
mov rax, 0
mov qword ptr [rdi+23040], rax
mov rax, 0
mov qword ptr [rdi+23048], rax
mov rax, 0
mov qword ptr [rdi+23056], rax
mov rax, 18446744073709551615
mov qword ptr [rdi+23064], rax
mov rax, 0
mov qword ptr [rdi+23072], rax
mov rax, 0
mov qword ptr [rdi+23080], rax
mov rax, 18446744073709551615
mov qword ptr [rdi+23088], rax
mov rax, 18446744073709551615
mov qword ptr [rdi+23096], rax
mov rax, 4611756387171549184
mov qword ptr [rdi+23104], rax
mov rax, 4611756387171549184
mov qword ptr [rdi+23112], rax
mov rax, 4611756387171549184
mov qword ptr [rdi+23120], rax
mov rax, 4611756387171549184
mov qword ptr [rdi+23128], rax
mov rax, 4611686018427371520
mov qword ptr [rdi+23136], rax
mov rax, 4611686018427371520
mov qword ptr [rdi+23144], rax
mov rax, 4611686018427371520
mov qword ptr [rdi+23152], rax
mov rax, 4611686018427371520
mov qword ptr [rdi+23160], rax
mov rax, 4611615649683177472
mov qword ptr [rdi+23168], rax
mov rax, 4611615649683177472
mov qword ptr [rdi+23176], rax
mov rax, 4611615649683177472
mov qword ptr [rdi+23184], rax
mov rax, 4611615649683177472
mov qword ptr [rdi+23192], rax
mov rax, 281474976710655
mov qword ptr [rdi+23200], rax
mov rax, 281474976710655
mov qword ptr [rdi+23208], rax
mov rax, 281474976710655
mov qword ptr [rdi+23216], rax
mov rax, 281474976710655
mov qword ptr [rdi+23224], rax
mov rax, 9259401935541272704
mov qword ptr [rdi+23232], rax
mov rax, 9259410765994033280
mov qword ptr [rdi+23240], rax
mov rax, 9259401935541272704
mov qword ptr [rdi+23248], rax
mov rax, 9259410765994033280
mov qword ptr [rdi+23256], rax
mov rax, 562958543355902
mov qword ptr [rdi+23264], rax
mov rax, 562949953421310
mov qword ptr [rdi+23272], rax
mov rax, 562941363486716
mov qword ptr [rdi+23280], rax
mov rax, 562949953421310
mov qword ptr [rdi+23288], rax
mov rax, 562949953421310
mov qword ptr [rdi+23296], rax
mov rax, 562949953421310
mov qword ptr [rdi+23304], rax
mov rax, 562949953421310
mov qword ptr [rdi+23312], rax
mov rax, 562949953421310
mov qword ptr [rdi+23320], rax
mov rax, 1125917086711804
mov qword ptr [rdi+23328], rax
mov rax, 1125899906842620
mov qword ptr [rdi+23336], rax
mov rax, 1125882726973432
mov qword ptr [rdi+23344], rax
mov rax, 1125899906842620
mov qword ptr [rdi+23352], rax
mov rax, 1125899906842620
mov qword ptr [rdi+23360], rax
mov rax, 1125899906842620
mov qword ptr [rdi+23368], rax
mov rax, 1125899906842620
mov qword ptr [rdi+23376], rax
mov rax, 1125899906842620
mov qword ptr [rdi+23384], rax
mov rax, 1688875630067706
mov qword ptr [rdi+23392], rax
mov rax, 1688849860263930
mov qword ptr [rdi+23400], rax
mov rax, 1688824090460148
mov qword ptr [rdi+23408], rax
mov rax, 1688849860263930
mov qword ptr [rdi+23416], rax
mov rax, 1688849860263930
mov qword ptr [rdi+23424], rax
mov rax, 1688849860263930
mov qword ptr [rdi+23432], rax
mov rax, 1688849860263930
mov qword ptr [rdi+23440], rax
mov rax, 1688849860263930
mov qword ptr [rdi+23448], rax
mov rax, 2251834173423608
mov qword ptr [rdi+23456], rax
mov rax, 2251799813685240
mov qword ptr [rdi+23464], rax
mov rax, 2251765453946864
mov qword ptr [rdi+23472], rax
mov rax, 2251799813685240
mov qword ptr [rdi+23480], rax
mov rax, 2251799813685240
mov qword ptr [rdi+23488], rax
mov rax, 2251799813685240
mov qword ptr [rdi+23496], rax
mov rax, 2251799813685240
mov qword ptr [rdi+23504], rax
mov rax, 2251799813685240
mov qword ptr [rdi+23512], rax
mov rax, 2814792716779510
mov qword ptr [rdi+23520], rax
mov rax, 2814749767106550
mov qword ptr [rdi+23528], rax
mov rax, 2814706817433580
mov qword ptr [rdi+23536], rax
mov rax, 2814749767106550
mov qword ptr [rdi+23544], rax
mov rax, 2814749767106550
mov qword ptr [rdi+23552], rax
mov rax, 2814749767106550
mov qword ptr [rdi+23560], rax
mov rax, 2814749767106550
mov qword ptr [rdi+23568], rax
mov rax, 2814749767106550
mov qword ptr [rdi+23576], rax
mov rax, 3377751260135412
mov qword ptr [rdi+23584], rax
mov rax, 3377699720527860
mov qword ptr [rdi+23592], rax
mov rax, 3377648180920296
mov qword ptr [rdi+23600], rax
mov rax, 3377699720527860
mov qword ptr [rdi+23608], rax
mov rax, 3377699720527860
mov qword ptr [rdi+23616], rax
mov rax, 3377699720527860
mov qword ptr [rdi+23624], rax
mov rax, 3377699720527860
mov qword ptr [rdi+23632], rax
mov rax, 3377699720527860
mov qword ptr [rdi+23640], rax
mov rax, 3940709803491314
mov qword ptr [rdi+23648], rax
mov rax, 3940649673949170
mov qword ptr [rdi+23656], rax
mov rax, 3940589544407012
mov qword ptr [rdi+23664], rax
mov rax, 3940649673949170
mov qword ptr [rdi+23672], rax
mov rax, 3940649673949170
mov qword ptr [rdi+23680], rax
mov rax, 3940649673949170
mov qword ptr [rdi+23688], rax
mov rax, 3940649673949170
mov qword ptr [rdi+23696], rax
mov rax, 3940649673949170
mov qword ptr [rdi+23704], rax
mov rax, 4503668346847216
mov qword ptr [rdi+23712], rax
mov rax, 4503599627370480
mov qword ptr [rdi+23720], rax
mov rax, 4503530907893728
mov qword ptr [rdi+23728], rax
mov rax, 4503599627370480
mov qword ptr [rdi+23736], rax
mov rax, 4503599627370480
mov qword ptr [rdi+23744], rax
mov rax, 4503599627370480
mov qword ptr [rdi+23752], rax
mov rax, 4503599627370480
mov qword ptr [rdi+23760], rax
mov rax, 4503599627370480
mov qword ptr [rdi+23768], rax
mov rax, 562958543355902
mov qword ptr [rdi+23776], rax
mov rax, 0
mov qword ptr [rdi+23784], rax
mov rax, 0
mov qword ptr [rdi+23792], rax
mov rax, 0
mov qword ptr [rdi+23800], rax
mov rax, 562949953421310
mov qword ptr [rdi+23808], rax
mov rax, 0
mov qword ptr [rdi+23816], rax
mov rax, 0
mov qword ptr [rdi+23824], rax
mov rax, 0
mov qword ptr [rdi+23832], rax
mov rax, 562941363486716
mov qword ptr [rdi+23840], rax
mov rax, 0
mov qword ptr [rdi+23848], rax
mov rax, 0
mov qword ptr [rdi+23856], rax
mov rax, 0
mov qword ptr [rdi+23864], rax
mov rax, 562949953421310
mov qword ptr [rdi+23872], rax
mov rax, 0
mov qword ptr [rdi+23880], rax
mov rax, 0
mov qword ptr [rdi+23888], rax
mov rax, 0
mov qword ptr [rdi+23896], rax
mov rax, 562949953421310
mov qword ptr [rdi+23904], rax
mov rax, 0
mov qword ptr [rdi+23912], rax
mov rax, 0
mov qword ptr [rdi+23920], rax
mov rax, 0
mov qword ptr [rdi+23928], rax
mov rax, 562949953421310
mov qword ptr [rdi+23936], rax
mov rax, 0
mov qword ptr [rdi+23944], rax
mov rax, 0
mov qword ptr [rdi+23952], rax
mov rax, 0
mov qword ptr [rdi+23960], rax
mov rax, 562949953421310
mov qword ptr [rdi+23968], rax
mov rax, 0
mov qword ptr [rdi+23976], rax
mov rax, 0
mov qword ptr [rdi+23984], rax
mov rax, 0
mov qword ptr [rdi+23992], rax
mov rax, 562949953421310
mov qword ptr [rdi+24000], rax
mov rax, 0
mov qword ptr [rdi+24008], rax
mov rax, 0
mov qword ptr [rdi+24016], rax
mov rax, 0
mov qword ptr [rdi+24024], rax
mov rax, 562958543355902
mov qword ptr [rdi+24032], rax
mov rax, 562958543355902
mov qword ptr [rdi+24040], rax
mov rax, 0
mov qword ptr [rdi+24048], rax
mov rax, 0
mov qword ptr [rdi+24056], rax
mov rax, 562949953421310
mov qword ptr [rdi+24064], rax
mov rax, 562949953421310
mov qword ptr [rdi+24072], rax
mov rax, 0
mov qword ptr [rdi+24080], rax
mov rax, 0
mov qword ptr [rdi+24088], rax
mov rax, 562941363486716
mov qword ptr [rdi+24096], rax
mov rax, 562941363486716
mov qword ptr [rdi+24104], rax
mov rax, 0
mov qword ptr [rdi+24112], rax
mov rax, 0
mov qword ptr [rdi+24120], rax
mov rax, 562949953421310
mov qword ptr [rdi+24128], rax
mov rax, 562949953421310
mov qword ptr [rdi+24136], rax
mov rax, 0
mov qword ptr [rdi+24144], rax
mov rax, 0
mov qword ptr [rdi+24152], rax
mov rax, 562949953421310
mov qword ptr [rdi+24160], rax
mov rax, 562949953421310
mov qword ptr [rdi+24168], rax
mov rax, 0
mov qword ptr [rdi+24176], rax
mov rax, 0
mov qword ptr [rdi+24184], rax
mov rax, 562949953421310
mov qword ptr [rdi+24192], rax
mov rax, 562949953421310
mov qword ptr [rdi+24200], rax
mov rax, 0
mov qword ptr [rdi+24208], rax
mov rax, 0
mov qword ptr [rdi+24216], rax
mov rax, 562949953421310
mov qword ptr [rdi+24224], rax
mov rax, 562949953421310
mov qword ptr [rdi+24232], rax
mov rax, 0
mov qword ptr [rdi+24240], rax
mov rax, 0
mov qword ptr [rdi+24248], rax
mov rax, 562949953421310
mov qword ptr [rdi+24256], rax
mov rax, 562949953421310
mov qword ptr [rdi+24264], rax
mov rax, 0
mov qword ptr [rdi+24272], rax
mov rax, 0
mov qword ptr [rdi+24280], rax
mov rax, 0
mov qword ptr [rdi+24288], rax
mov rax, 0
mov qword ptr [rdi+24296], rax
mov rax, 562958543355902
mov qword ptr [rdi+24304], rax
mov rax, 562958543355902
mov qword ptr [rdi+24312], rax
mov rax, 0
mov qword ptr [rdi+24320], rax
mov rax, 0
mov qword ptr [rdi+24328], rax
mov rax, 562949953421310
mov qword ptr [rdi+24336], rax
mov rax, 562949953421310
mov qword ptr [rdi+24344], rax
mov rax, 0
mov qword ptr [rdi+24352], rax
mov rax, 0
mov qword ptr [rdi+24360], rax
mov rax, 562941363486716
mov qword ptr [rdi+24368], rax
mov rax, 562941363486716
mov qword ptr [rdi+24376], rax
mov rax, 0
mov qword ptr [rdi+24384], rax
mov rax, 0
mov qword ptr [rdi+24392], rax
mov rax, 562949953421310
mov qword ptr [rdi+24400], rax
mov rax, 562949953421310
mov qword ptr [rdi+24408], rax
mov rax, 0
mov qword ptr [rdi+24416], rax
mov rax, 0
mov qword ptr [rdi+24424], rax
mov rax, 562949953421310
mov qword ptr [rdi+24432], rax
mov rax, 562949953421310
mov qword ptr [rdi+24440], rax
mov rax, 0
mov qword ptr [rdi+24448], rax
mov rax, 0
mov qword ptr [rdi+24456], rax
mov rax, 562949953421310
mov qword ptr [rdi+24464], rax
mov rax, 562949953421310
mov qword ptr [rdi+24472], rax
mov rax, 0
mov qword ptr [rdi+24480], rax
mov rax, 0
mov qword ptr [rdi+24488], rax
mov rax, 562949953421310
mov qword ptr [rdi+24496], rax
mov rax, 562949953421310
mov qword ptr [rdi+24504], rax
mov rax, 0
mov qword ptr [rdi+24512], rax
mov rax, 0
mov qword ptr [rdi+24520], rax
mov rax, 562949953421310
mov qword ptr [rdi+24528], rax
mov rax, 562949953421310
mov qword ptr [rdi+24536], rax
mov rax, 562958543355902
mov qword ptr [rdi+24544], rax
mov rax, 562958543355902
mov qword ptr [rdi+24552], rax
mov rax, 562958543355902
mov qword ptr [rdi+24560], rax
mov rax, 0
mov qword ptr [rdi+24568], rax
mov rax, 562949953421310
mov qword ptr [rdi+24576], rax
mov rax, 562949953421310
mov qword ptr [rdi+24584], rax
mov rax, 562949953421310
mov qword ptr [rdi+24592], rax
mov rax, 0
mov qword ptr [rdi+24600], rax
mov rax, 562941363486716
mov qword ptr [rdi+24608], rax
mov rax, 562941363486716
mov qword ptr [rdi+24616], rax
mov rax, 562941363486716
mov qword ptr [rdi+24624], rax
mov rax, 0
mov qword ptr [rdi+24632], rax
mov rax, 562949953421310
mov qword ptr [rdi+24640], rax
mov rax, 562949953421310
mov qword ptr [rdi+24648], rax
mov rax, 562949953421310
mov qword ptr [rdi+24656], rax
mov rax, 0
mov qword ptr [rdi+24664], rax
mov rax, 562949953421310
mov qword ptr [rdi+24672], rax
mov rax, 562949953421310
mov qword ptr [rdi+24680], rax
mov rax, 562949953421310
mov qword ptr [rdi+24688], rax
mov rax, 0
mov qword ptr [rdi+24696], rax
mov rax, 562949953421310
mov qword ptr [rdi+24704], rax
mov rax, 562949953421310
mov qword ptr [rdi+24712], rax
mov rax, 562949953421310
mov qword ptr [rdi+24720], rax
mov rax, 0
mov qword ptr [rdi+24728], rax
mov rax, 562949953421310
mov qword ptr [rdi+24736], rax
mov rax, 562949953421310
mov qword ptr [rdi+24744], rax
mov rax, 562949953421310
mov qword ptr [rdi+24752], rax
mov rax, 0
mov qword ptr [rdi+24760], rax
mov rax, 562949953421310
mov qword ptr [rdi+24768], rax
mov rax, 562949953421310
mov qword ptr [rdi+24776], rax
mov rax, 562949953421310
mov qword ptr [rdi+24784], rax
mov rax, 0
mov qword ptr [rdi+24792], rax
mov rax, 1125917086711804
mov qword ptr [rdi+24800], rax
mov rax, 1125917086711804
mov qword ptr [rdi+24808], rax
mov rax, 1125917086711804
mov qword ptr [rdi+24816], rax
mov rax, 1125917086711804
mov qword ptr [rdi+24824], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24832], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24840], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24848], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24856], rax
mov rax, 1125882726973432
mov qword ptr [rdi+24864], rax
mov rax, 1125882726973432
mov qword ptr [rdi+24872], rax
mov rax, 1125882726973432
mov qword ptr [rdi+24880], rax
mov rax, 1125882726973432
mov qword ptr [rdi+24888], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24896], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24904], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24912], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24920], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24928], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24936], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24944], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24952], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24960], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24968], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24976], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24984], rax
mov rax, 1125899906842620
mov qword ptr [rdi+24992], rax
mov rax, 1125899906842620
mov qword ptr [rdi+25000], rax
mov rax, 1125899906842620
mov qword ptr [rdi+25008], rax
mov rax, 1125899906842620
mov qword ptr [rdi+25016], rax
mov rax, 1125899906842620
mov qword ptr [rdi+25024], rax
mov rax, 1125899906842620
mov qword ptr [rdi+25032], rax
mov rax, 1125899906842620
mov qword ptr [rdi+25040], rax
mov rax, 1125899906842620
mov qword ptr [rdi+25048], rax
mov rax, 562958543355902
mov qword ptr [rdi+25056], rax
mov rax, 562958543355902
mov qword ptr [rdi+25064], rax
mov rax, 562958543355902
mov qword ptr [rdi+25072], rax
mov rax, 562958543355902
mov qword ptr [rdi+25080], rax
mov rax, 562949953421310
mov qword ptr [rdi+25088], rax
mov rax, 562949953421310
mov qword ptr [rdi+25096], rax
mov rax, 562949953421310
mov qword ptr [rdi+25104], rax
mov rax, 562949953421310
mov qword ptr [rdi+25112], rax
mov rax, 562941363486716
mov qword ptr [rdi+25120], rax
mov rax, 562941363486716
mov qword ptr [rdi+25128], rax
mov rax, 562941363486716
mov qword ptr [rdi+25136], rax
mov rax, 562941363486716
mov qword ptr [rdi+25144], rax
mov rax, 562949953421310
mov qword ptr [rdi+25152], rax
mov rax, 562949953421310
mov qword ptr [rdi+25160], rax
mov rax, 562949953421310
mov qword ptr [rdi+25168], rax
mov rax, 562949953421310
mov qword ptr [rdi+25176], rax
mov rax, 562949953421310
mov qword ptr [rdi+25184], rax
mov rax, 562949953421310
mov qword ptr [rdi+25192], rax
mov rax, 562949953421310
mov qword ptr [rdi+25200], rax
mov rax, 562949953421310
mov qword ptr [rdi+25208], rax
mov rax, 562949953421310
mov qword ptr [rdi+25216], rax
mov rax, 562949953421310
mov qword ptr [rdi+25224], rax
mov rax, 562949953421310
mov qword ptr [rdi+25232], rax
mov rax, 562949953421310
mov qword ptr [rdi+25240], rax
mov rax, 562949953421310
mov qword ptr [rdi+25248], rax
mov rax, 562949953421310
mov qword ptr [rdi+25256], rax
mov rax, 562949953421310
mov qword ptr [rdi+25264], rax
mov rax, 562949953421310
mov qword ptr [rdi+25272], rax
mov rax, 562949953421310
mov qword ptr [rdi+25280], rax
mov rax, 562949953421310
mov qword ptr [rdi+25288], rax
mov rax, 562949953421310
mov qword ptr [rdi+25296], rax
mov rax, 562949953421310
mov qword ptr [rdi+25304], rax
mov rax, 1688875630067706
mov qword ptr [rdi+25312], rax
mov rax, 1688875630067706
mov qword ptr [rdi+25320], rax
mov rax, 1688875630067706
mov qword ptr [rdi+25328], rax
mov rax, 1688875630067706
mov qword ptr [rdi+25336], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25344], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25352], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25360], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25368], rax
mov rax, 1688824090460148
mov qword ptr [rdi+25376], rax
mov rax, 1688824090460148
mov qword ptr [rdi+25384], rax
mov rax, 1688824090460148
mov qword ptr [rdi+25392], rax
mov rax, 1688824090460148
mov qword ptr [rdi+25400], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25408], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25416], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25424], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25432], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25440], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25448], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25456], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25464], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25472], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25480], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25488], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25496], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25504], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25512], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25520], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25528], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25536], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25544], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25552], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25560], rax
mov rax, 0
mov qword ptr [rdi+25568], rax
mov rax, 0
mov qword ptr [rdi+25576], rax
mov rax, 562958543355902
mov qword ptr [rdi+25584], rax
mov rax, 0
mov qword ptr [rdi+25592], rax
mov rax, 0
mov qword ptr [rdi+25600], rax
mov rax, 0
mov qword ptr [rdi+25608], rax
mov rax, 562949953421310
mov qword ptr [rdi+25616], rax
mov rax, 0
mov qword ptr [rdi+25624], rax
mov rax, 0
mov qword ptr [rdi+25632], rax
mov rax, 0
mov qword ptr [rdi+25640], rax
mov rax, 562941363486716
mov qword ptr [rdi+25648], rax
mov rax, 0
mov qword ptr [rdi+25656], rax
mov rax, 0
mov qword ptr [rdi+25664], rax
mov rax, 0
mov qword ptr [rdi+25672], rax
mov rax, 562949953421310
mov qword ptr [rdi+25680], rax
mov rax, 0
mov qword ptr [rdi+25688], rax
mov rax, 0
mov qword ptr [rdi+25696], rax
mov rax, 0
mov qword ptr [rdi+25704], rax
mov rax, 562949953421310
mov qword ptr [rdi+25712], rax
mov rax, 0
mov qword ptr [rdi+25720], rax
mov rax, 0
mov qword ptr [rdi+25728], rax
mov rax, 0
mov qword ptr [rdi+25736], rax
mov rax, 562949953421310
mov qword ptr [rdi+25744], rax
mov rax, 0
mov qword ptr [rdi+25752], rax
mov rax, 0
mov qword ptr [rdi+25760], rax
mov rax, 0
mov qword ptr [rdi+25768], rax
mov rax, 562949953421310
mov qword ptr [rdi+25776], rax
mov rax, 0
mov qword ptr [rdi+25784], rax
mov rax, 0
mov qword ptr [rdi+25792], rax
mov rax, 0
mov qword ptr [rdi+25800], rax
mov rax, 562949953421310
mov qword ptr [rdi+25808], rax
mov rax, 0
mov qword ptr [rdi+25816], rax
mov rax, 562958543355902
mov qword ptr [rdi+25824], rax
mov rax, 562958543355902
mov qword ptr [rdi+25832], rax
mov rax, 1688875630067706
mov qword ptr [rdi+25840], rax
mov rax, 0
mov qword ptr [rdi+25848], rax
mov rax, 562949953421310
mov qword ptr [rdi+25856], rax
mov rax, 562949953421310
mov qword ptr [rdi+25864], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25872], rax
mov rax, 0
mov qword ptr [rdi+25880], rax
mov rax, 562941363486716
mov qword ptr [rdi+25888], rax
mov rax, 562941363486716
mov qword ptr [rdi+25896], rax
mov rax, 1688824090460148
mov qword ptr [rdi+25904], rax
mov rax, 0
mov qword ptr [rdi+25912], rax
mov rax, 562949953421310
mov qword ptr [rdi+25920], rax
mov rax, 562949953421310
mov qword ptr [rdi+25928], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25936], rax
mov rax, 0
mov qword ptr [rdi+25944], rax
mov rax, 562949953421310
mov qword ptr [rdi+25952], rax
mov rax, 562949953421310
mov qword ptr [rdi+25960], rax
mov rax, 1688849860263930
mov qword ptr [rdi+25968], rax
mov rax, 0
mov qword ptr [rdi+25976], rax
mov rax, 562949953421310
mov qword ptr [rdi+25984], rax
mov rax, 562949953421310
mov qword ptr [rdi+25992], rax
mov rax, 1688849860263930
mov qword ptr [rdi+26000], rax
mov rax, 0
mov qword ptr [rdi+26008], rax
mov rax, 562949953421310
mov qword ptr [rdi+26016], rax
mov rax, 562949953421310
mov qword ptr [rdi+26024], rax
mov rax, 1688849860263930
mov qword ptr [rdi+26032], rax
mov rax, 0
mov qword ptr [rdi+26040], rax
mov rax, 562949953421310
mov qword ptr [rdi+26048], rax
mov rax, 562949953421310
mov qword ptr [rdi+26056], rax
mov rax, 1688849860263930
mov qword ptr [rdi+26064], rax
mov rax, 0
mov qword ptr [rdi+26072], rax
mov rax, 562958543355902
mov qword ptr [rdi+26080], rax
mov rax, 0
mov qword ptr [rdi+26088], rax
mov rax, 1125917086711804
mov qword ptr [rdi+26096], rax
mov rax, 0
mov qword ptr [rdi+26104], rax
mov rax, 562949953421310
mov qword ptr [rdi+26112], rax
mov rax, 0
mov qword ptr [rdi+26120], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26128], rax
mov rax, 0
mov qword ptr [rdi+26136], rax
mov rax, 562941363486716
mov qword ptr [rdi+26144], rax
mov rax, 0
mov qword ptr [rdi+26152], rax
mov rax, 1125882726973432
mov qword ptr [rdi+26160], rax
mov rax, 0
mov qword ptr [rdi+26168], rax
mov rax, 562949953421310
mov qword ptr [rdi+26176], rax
mov rax, 0
mov qword ptr [rdi+26184], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26192], rax
mov rax, 0
mov qword ptr [rdi+26200], rax
mov rax, 562949953421310
mov qword ptr [rdi+26208], rax
mov rax, 0
mov qword ptr [rdi+26216], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26224], rax
mov rax, 0
mov qword ptr [rdi+26232], rax
mov rax, 562949953421310
mov qword ptr [rdi+26240], rax
mov rax, 0
mov qword ptr [rdi+26248], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26256], rax
mov rax, 0
mov qword ptr [rdi+26264], rax
mov rax, 562949953421310
mov qword ptr [rdi+26272], rax
mov rax, 0
mov qword ptr [rdi+26280], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26288], rax
mov rax, 0
mov qword ptr [rdi+26296], rax
mov rax, 562949953421310
mov qword ptr [rdi+26304], rax
mov rax, 0
mov qword ptr [rdi+26312], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26320], rax
mov rax, 0
mov qword ptr [rdi+26328], rax
mov rax, 0
mov qword ptr [rdi+26336], rax
mov rax, 1125917086711804
mov qword ptr [rdi+26344], rax
mov rax, 0
mov qword ptr [rdi+26352], rax
mov rax, 0
mov qword ptr [rdi+26360], rax
mov rax, 0
mov qword ptr [rdi+26368], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26376], rax
mov rax, 0
mov qword ptr [rdi+26384], rax
mov rax, 0
mov qword ptr [rdi+26392], rax
mov rax, 0
mov qword ptr [rdi+26400], rax
mov rax, 1125882726973432
mov qword ptr [rdi+26408], rax
mov rax, 0
mov qword ptr [rdi+26416], rax
mov rax, 0
mov qword ptr [rdi+26424], rax
mov rax, 0
mov qword ptr [rdi+26432], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26440], rax
mov rax, 0
mov qword ptr [rdi+26448], rax
mov rax, 0
mov qword ptr [rdi+26456], rax
mov rax, 0
mov qword ptr [rdi+26464], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26472], rax
mov rax, 0
mov qword ptr [rdi+26480], rax
mov rax, 0
mov qword ptr [rdi+26488], rax
mov rax, 0
mov qword ptr [rdi+26496], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26504], rax
mov rax, 0
mov qword ptr [rdi+26512], rax
mov rax, 0
mov qword ptr [rdi+26520], rax
mov rax, 0
mov qword ptr [rdi+26528], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26536], rax
mov rax, 0
mov qword ptr [rdi+26544], rax
mov rax, 0
mov qword ptr [rdi+26552], rax
mov rax, 0
mov qword ptr [rdi+26560], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26568], rax
mov rax, 0
mov qword ptr [rdi+26576], rax
mov rax, 0
mov qword ptr [rdi+26584], rax
mov rax, 1125917086711804
mov qword ptr [rdi+26592], rax
mov rax, 0
mov qword ptr [rdi+26600], rax
mov rax, 562958543355902
mov qword ptr [rdi+26608], rax
mov rax, 0
mov qword ptr [rdi+26616], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26624], rax
mov rax, 0
mov qword ptr [rdi+26632], rax
mov rax, 562949953421310
mov qword ptr [rdi+26640], rax
mov rax, 0
mov qword ptr [rdi+26648], rax
mov rax, 1125882726973432
mov qword ptr [rdi+26656], rax
mov rax, 0
mov qword ptr [rdi+26664], rax
mov rax, 562941363486716
mov qword ptr [rdi+26672], rax
mov rax, 0
mov qword ptr [rdi+26680], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26688], rax
mov rax, 0
mov qword ptr [rdi+26696], rax
mov rax, 562949953421310
mov qword ptr [rdi+26704], rax
mov rax, 0
mov qword ptr [rdi+26712], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26720], rax
mov rax, 0
mov qword ptr [rdi+26728], rax
mov rax, 562949953421310
mov qword ptr [rdi+26736], rax
mov rax, 0
mov qword ptr [rdi+26744], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26752], rax
mov rax, 0
mov qword ptr [rdi+26760], rax
mov rax, 562949953421310
mov qword ptr [rdi+26768], rax
mov rax, 0
mov qword ptr [rdi+26776], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26784], rax
mov rax, 0
mov qword ptr [rdi+26792], rax
mov rax, 562949953421310
mov qword ptr [rdi+26800], rax
mov rax, 0
mov qword ptr [rdi+26808], rax
mov rax, 1125899906842620
mov qword ptr [rdi+26816], rax
mov rax, 0
mov qword ptr [rdi+26824], rax
mov rax, 562949953421310
mov qword ptr [rdi+26832], rax
mov rax, 0
mov qword ptr [rdi+26840], rax
mov rax, 0
mov qword ptr [rdi+26848], rax
mov rax, 562958543355902
mov qword ptr [rdi+26856], rax
mov rax, 0
mov qword ptr [rdi+26864], rax
mov rax, 0
mov qword ptr [rdi+26872], rax
mov rax, 0
mov qword ptr [rdi+26880], rax
mov rax, 562949953421310
mov qword ptr [rdi+26888], rax
mov rax, 0
mov qword ptr [rdi+26896], rax
mov rax, 0
mov qword ptr [rdi+26904], rax
mov rax, 0
mov qword ptr [rdi+26912], rax
mov rax, 562941363486716
mov qword ptr [rdi+26920], rax
mov rax, 0
mov qword ptr [rdi+26928], rax
mov rax, 0
mov qword ptr [rdi+26936], rax
mov rax, 0
mov qword ptr [rdi+26944], rax
mov rax, 562949953421310
mov qword ptr [rdi+26952], rax
mov rax, 0
mov qword ptr [rdi+26960], rax
mov rax, 0
mov qword ptr [rdi+26968], rax
mov rax, 0
mov qword ptr [rdi+26976], rax
mov rax, 562949953421310
mov qword ptr [rdi+26984], rax
mov rax, 0
mov qword ptr [rdi+26992], rax
mov rax, 0
mov qword ptr [rdi+27000], rax
mov rax, 0
mov qword ptr [rdi+27008], rax
mov rax, 562949953421310
mov qword ptr [rdi+27016], rax
mov rax, 0
mov qword ptr [rdi+27024], rax
mov rax, 0
mov qword ptr [rdi+27032], rax
mov rax, 0
mov qword ptr [rdi+27040], rax
mov rax, 562949953421310
mov qword ptr [rdi+27048], rax
mov rax, 0
mov qword ptr [rdi+27056], rax
mov rax, 0
mov qword ptr [rdi+27064], rax
mov rax, 0
mov qword ptr [rdi+27072], rax
mov rax, 562949953421310
mov qword ptr [rdi+27080], rax
mov rax, 0
mov qword ptr [rdi+27088], rax
mov rax, 0
mov qword ptr [rdi+27096], rax
mov rax, 562958543355902
mov qword ptr [rdi+27104], rax
mov rax, 0
mov qword ptr [rdi+27112], rax
mov rax, 0
mov qword ptr [rdi+27120], rax
mov rax, 562958543355902
mov qword ptr [rdi+27128], rax
mov rax, 562949953421310
mov qword ptr [rdi+27136], rax
mov rax, 0
mov qword ptr [rdi+27144], rax
mov rax, 0
mov qword ptr [rdi+27152], rax
mov rax, 562949953421310
mov qword ptr [rdi+27160], rax
mov rax, 562941363486716
mov qword ptr [rdi+27168], rax
mov rax, 0
mov qword ptr [rdi+27176], rax
mov rax, 0
mov qword ptr [rdi+27184], rax
mov rax, 562941363486716
mov qword ptr [rdi+27192], rax
mov rax, 562949953421310
mov qword ptr [rdi+27200], rax
mov rax, 0
mov qword ptr [rdi+27208], rax
mov rax, 0
mov qword ptr [rdi+27216], rax
mov rax, 562949953421310
mov qword ptr [rdi+27224], rax
mov rax, 562949953421310
mov qword ptr [rdi+27232], rax
mov rax, 0
mov qword ptr [rdi+27240], rax
mov rax, 0
mov qword ptr [rdi+27248], rax
mov rax, 562949953421310
mov qword ptr [rdi+27256], rax
mov rax, 562949953421310
mov qword ptr [rdi+27264], rax
mov rax, 0
mov qword ptr [rdi+27272], rax
mov rax, 0
mov qword ptr [rdi+27280], rax
mov rax, 562949953421310
mov qword ptr [rdi+27288], rax
mov rax, 562949953421310
mov qword ptr [rdi+27296], rax
mov rax, 0
mov qword ptr [rdi+27304], rax
mov rax, 0
mov qword ptr [rdi+27312], rax
mov rax, 562949953421310
mov qword ptr [rdi+27320], rax
mov rax, 562949953421310
mov qword ptr [rdi+27328], rax
mov rax, 0
mov qword ptr [rdi+27336], rax
mov rax, 0
mov qword ptr [rdi+27344], rax
mov rax, 562949953421310
mov qword ptr [rdi+27352], rax
lea r10, [rdi+20800]
mov eax, 1
kmovw k1, eax
vmovdqu64 ymm0 {{k1}} {{z}}, ymmword ptr [rdi+2240]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+2256]{{1to4}}
mov eax, 2
kmovw k2, eax
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+2248]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+2248]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+2976]
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+2240]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+2240]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+2240]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+2256]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+2256]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+2256]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+2248]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+2248]{{1to4}}
vmovdqu64 ymm1 {{k1}} {{z}}, ymmword ptr [rdi+2272]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+2288]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+2280]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+2280]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3008]
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+2272]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+2272]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+2272]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+2288]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+2288]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+2288]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+2280]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+2280]{{1to4}}
vmovdqu64 ymm2 {{k1}} {{z}}, ymmword ptr [rdi+2304]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+2320]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+2312]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+2312]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3040]
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+2304]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+2304]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+2304]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+2320]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+2320]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+2320]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+2312]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+2312]{{1to4}}
vmovdqu64 ymm3 {{k1}} {{z}}, ymmword ptr [rdi+2336]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+2352]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+2344]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+2344]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3072]
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+2336]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+2336]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+2336]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+2352]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+2352]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+2352]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+2344]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+2344]{{1to4}}
vmovdqu64 ymm4 {{k1}} {{z}}, ymmword ptr [rdi+2368]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+2384]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+2376]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+2376]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3104]
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+2368]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+2368]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+2368]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+2384]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+2384]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+2384]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+2376]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+2376]{{1to4}}
vmovdqu64 ymm5 {{k1}} {{z}}, ymmword ptr [rdi+2400]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+2416]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+2408]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+2408]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3136]
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+2400]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+2400]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+2400]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+2416]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+2416]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+2416]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+2408]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+2408]{{1to4}}
vmovdqu64 ymm6 {{k1}} {{z}}, ymmword ptr [rdi+2432]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+2448]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+2440]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+2440]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3168]
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+2432]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+2432]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+2432]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+2448]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+2448]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+2448]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+2440]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+2440]{{1to4}}
vmovdqu64 ymm7 {{k1}} {{z}}, ymmword ptr [rdi+2464]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+2480]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+2472]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+2472]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3200]
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+2464]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+2464]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+2464]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+2480]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+2480]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+2480]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+2472]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+2472]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7680], ymm0
vmovdqu64 ymmword ptr [rdi+7712], ymm1
vmovdqu64 ymmword ptr [rdi+7744], ymm2
vmovdqu64 ymmword ptr [rdi+7776], ymm3
vmovdqu64 ymmword ptr [rdi+7808], ymm4
vmovdqu64 ymmword ptr [rdi+7840], ymm5
vmovdqu64 ymmword ptr [rdi+7872], ymm6
vmovdqu64 ymmword ptr [rdi+7904], ymm7
mov eax, 5
kmovw k3, eax
vpermq ymm0 {{k3}} {{z}}, ymmword ptr [rdi+7680], 212
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+2240]{{1to4}}
mov eax, 7
kmovw k4, eax
vpermq ymm8 {{k4}} {{z}}, ymmword ptr [rdi+7680], 212
vpermq ymm1 {{k3}} {{z}}, ymmword ptr [rdi+7712], 212
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+2272]{{1to4}}
vpermq ymm9 {{k4}} {{z}}, ymmword ptr [rdi+7712], 212
vpermq ymm2 {{k3}} {{z}}, ymmword ptr [rdi+7744], 212
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+2304]{{1to4}}
vpermq ymm10 {{k4}} {{z}}, ymmword ptr [rdi+7744], 212
vpermq ymm3 {{k3}} {{z}}, ymmword ptr [rdi+7776], 212
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+2336]{{1to4}}
vpermq ymm11 {{k4}} {{z}}, ymmword ptr [rdi+7776], 212
vpermq ymm4 {{k3}} {{z}}, ymmword ptr [rdi+7808], 212
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+2368]{{1to4}}
vpermq ymm12 {{k4}} {{z}}, ymmword ptr [rdi+7808], 212
vpermq ymm5 {{k3}} {{z}}, ymmword ptr [rdi+7840], 212
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+2400]{{1to4}}
vpermq ymm13 {{k4}} {{z}}, ymmword ptr [rdi+7840], 212
vpermq ymm6 {{k3}} {{z}}, ymmword ptr [rdi+7872], 212
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+2432]{{1to4}}
vpermq ymm14 {{k4}} {{z}}, ymmword ptr [rdi+7872], 212
vpermq ymm7 {{k3}} {{z}}, ymmword ptr [rdi+7904], 212
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+2464]{{1to4}}
vpermq ymm15 {{k4}} {{z}}, ymmword ptr [rdi+7904], 212
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7936], ymm0
vmovdqu64 ymmword ptr [rdi+7968], ymm1
vmovdqu64 ymmword ptr [rdi+8000], ymm2
vmovdqu64 ymmword ptr [rdi+8032], ymm3
vmovdqu64 ymmword ptr [rdi+8064], ymm4
vmovdqu64 ymmword ptr [rdi+8096], ymm5
vmovdqu64 ymmword ptr [rdi+8128], ymm6
vmovdqu64 ymmword ptr [rdi+8160], ymm7
vpbroadcastq ymm0 {{k2}} {{z}}, qword ptr [rdi+7680]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+7944]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+7944]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+7944]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+7936]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+2976]
vpxorq ymm8, ymm8, ymm8
mov eax, 3
kmovw k5, eax
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+7944]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+7944]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+7944]{{1to4}}
vpsubq ymm8 {{k5}}, ymm8, qword ptr [rdi+7936]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+3232]
vpbroadcastq ymm1 {{k2}} {{z}}, qword ptr [rdi+7712]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+7976]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+7976]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+7976]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+7968]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3008]
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+7976]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+7976]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+7976]{{1to4}}
vpsubq ymm9 {{k5}}, ymm9, qword ptr [rdi+7968]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3264]
vpbroadcastq ymm2 {{k2}} {{z}}, qword ptr [rdi+7744]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8008]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8008]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8008]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8000]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3040]
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+8008]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+8008]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+8008]{{1to4}}
vpsubq ymm10 {{k5}}, ymm10, qword ptr [rdi+8000]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3296]
vpbroadcastq ymm3 {{k2}} {{z}}, qword ptr [rdi+7776]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8040]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8040]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8040]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8032]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3072]
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+8040]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+8040]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+8040]{{1to4}}
vpsubq ymm11 {{k5}}, ymm11, qword ptr [rdi+8032]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3328]
vpbroadcastq ymm4 {{k2}} {{z}}, qword ptr [rdi+7808]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8072]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8072]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8072]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8064]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3104]
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+8072]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+8072]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+8072]{{1to4}}
vpsubq ymm12 {{k5}}, ymm12, qword ptr [rdi+8064]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3360]
vpbroadcastq ymm5 {{k2}} {{z}}, qword ptr [rdi+7840]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8104]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8104]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8104]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8096]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3136]
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+8104]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+8104]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+8104]{{1to4}}
vpsubq ymm13 {{k5}}, ymm13, qword ptr [rdi+8096]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3392]
vpbroadcastq ymm6 {{k2}} {{z}}, qword ptr [rdi+7872]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8136]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8136]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8136]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8128]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3168]
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+8136]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+8136]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+8136]{{1to4}}
vpsubq ymm14 {{k5}}, ymm14, qword ptr [rdi+8128]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3424]
vpbroadcastq ymm7 {{k2}} {{z}}, qword ptr [rdi+7904]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8168]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8168]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8168]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8160]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3200]
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+8168]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+8168]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+8168]{{1to4}}
vpsubq ymm15 {{k5}}, ymm15, qword ptr [rdi+8160]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3456]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7680], ymm0
vmovdqu64 ymmword ptr [rdi+7712], ymm1
vmovdqu64 ymmword ptr [rdi+7744], ymm2
vmovdqu64 ymmword ptr [rdi+7776], ymm3
vmovdqu64 ymmword ptr [rdi+7808], ymm4
vmovdqu64 ymmword ptr [rdi+7840], ymm5
vmovdqu64 ymmword ptr [rdi+7872], ymm6
vmovdqu64 ymmword ptr [rdi+7904], ymm7
vmovdqu64 ymm0 {{k1}} {{z}}, ymmword ptr [rdi+7680]
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+2248]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+2248]{{1to4}}
mov eax, 12
kmovw k6, eax
vpaddq ymm0 {{k6}}, ymm0, qword ptr [rdi+7688]{{1to4}}
vpaddq ymm0 {{k6}}, ymm0, qword ptr [rdi+7688]{{1to4}}
vpsubq ymm0 {{k6}}, ymm0, qword ptr [rdi+7952]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+3488]
mov eax, 8
kmovw k7, eax
vpbroadcastq ymm8 {{k7}} {{z}}, qword ptr [rdi+7952]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+7944]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+7944]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+7944]{{1to4}}
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+7936]{{1to4}}
mov eax, 6
kmovw k3, eax
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+7688]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+7688]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+7952]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+3744]
vmovdqu64 ymm1 {{k1}} {{z}}, ymmword ptr [rdi+7712]
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+2280]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+2280]{{1to4}}
vpaddq ymm1 {{k6}}, ymm1, qword ptr [rdi+7720]{{1to4}}
vpaddq ymm1 {{k6}}, ymm1, qword ptr [rdi+7720]{{1to4}}
vpsubq ymm1 {{k6}}, ymm1, qword ptr [rdi+7984]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3520]
vpbroadcastq ymm9 {{k7}} {{z}}, qword ptr [rdi+7984]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+7976]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+7976]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+7976]{{1to4}}
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+7968]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+7720]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+7720]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+7984]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3776]
vmovdqu64 ymm2 {{k1}} {{z}}, ymmword ptr [rdi+7744]
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+2312]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+2312]{{1to4}}
vpaddq ymm2 {{k6}}, ymm2, qword ptr [rdi+7752]{{1to4}}
vpaddq ymm2 {{k6}}, ymm2, qword ptr [rdi+7752]{{1to4}}
vpsubq ymm2 {{k6}}, ymm2, qword ptr [rdi+8016]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3552]
vpbroadcastq ymm10 {{k7}} {{z}}, qword ptr [rdi+8016]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+8008]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+8008]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+8008]{{1to4}}
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+8000]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+7752]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+7752]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+8016]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3808]
vmovdqu64 ymm3 {{k1}} {{z}}, ymmword ptr [rdi+7776]
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+2344]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+2344]{{1to4}}
vpaddq ymm3 {{k6}}, ymm3, qword ptr [rdi+7784]{{1to4}}
vpaddq ymm3 {{k6}}, ymm3, qword ptr [rdi+7784]{{1to4}}
vpsubq ymm3 {{k6}}, ymm3, qword ptr [rdi+8048]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3584]
vpbroadcastq ymm11 {{k7}} {{z}}, qword ptr [rdi+8048]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+8040]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+8040]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+8040]{{1to4}}
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+8032]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+7784]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+7784]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+8048]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3840]
vmovdqu64 ymm4 {{k1}} {{z}}, ymmword ptr [rdi+7808]
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+2376]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+2376]{{1to4}}
vpaddq ymm4 {{k6}}, ymm4, qword ptr [rdi+7816]{{1to4}}
vpaddq ymm4 {{k6}}, ymm4, qword ptr [rdi+7816]{{1to4}}
vpsubq ymm4 {{k6}}, ymm4, qword ptr [rdi+8080]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3616]
vpbroadcastq ymm12 {{k7}} {{z}}, qword ptr [rdi+8080]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+8072]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+8072]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+8072]{{1to4}}
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+8064]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+7816]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+7816]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+8080]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3872]
vmovdqu64 ymm5 {{k1}} {{z}}, ymmword ptr [rdi+7840]
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+2408]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+2408]{{1to4}}
vpaddq ymm5 {{k6}}, ymm5, qword ptr [rdi+7848]{{1to4}}
vpaddq ymm5 {{k6}}, ymm5, qword ptr [rdi+7848]{{1to4}}
vpsubq ymm5 {{k6}}, ymm5, qword ptr [rdi+8112]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3648]
vpbroadcastq ymm13 {{k7}} {{z}}, qword ptr [rdi+8112]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+8104]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+8104]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+8104]{{1to4}}
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+8096]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+7848]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+7848]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+8112]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3904]
vmovdqu64 ymm6 {{k1}} {{z}}, ymmword ptr [rdi+7872]
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+2440]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+2440]{{1to4}}
vpaddq ymm6 {{k6}}, ymm6, qword ptr [rdi+7880]{{1to4}}
vpaddq ymm6 {{k6}}, ymm6, qword ptr [rdi+7880]{{1to4}}
vpsubq ymm6 {{k6}}, ymm6, qword ptr [rdi+8144]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3680]
vpbroadcastq ymm14 {{k7}} {{z}}, qword ptr [rdi+8144]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+8136]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+8136]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+8136]{{1to4}}
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+8128]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+7880]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+7880]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+8144]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3936]
vmovdqu64 ymm7 {{k1}} {{z}}, ymmword ptr [rdi+7904]
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+2472]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+2472]{{1to4}}
vpaddq ymm7 {{k6}}, ymm7, qword ptr [rdi+7912]{{1to4}}
vpaddq ymm7 {{k6}}, ymm7, qword ptr [rdi+7912]{{1to4}}
vpsubq ymm7 {{k6}}, ymm7, qword ptr [rdi+8176]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3712]
vpbroadcastq ymm15 {{k7}} {{z}}, qword ptr [rdi+8176]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+8168]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+8168]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+8168]{{1to4}}
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+8160]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+7912]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+7912]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+8176]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3968]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+4608], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+4640], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+4672], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+4704], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+4736], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+4768], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+4800], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+4832], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+4864], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+4896], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+4928], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+4960], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+4992], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+5024], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+5056], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+5088], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+5120], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+5152], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+5184], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+5216], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+5248], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+5280], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+5312], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+5344], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+5376], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+5408], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+5440], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+5472], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+5504], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+5536], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+5568], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+5600], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
call {vg_p384_proto_plane}
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+5632], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+5664], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+5696], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+5728], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+5760], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+5792], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+5824], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+5856], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+5888], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+5920], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+5952], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+5984], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+6016], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+6048], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+6080], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+6112], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+6144], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+6176], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+6208], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+6240], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+6272], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+6304], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+6336], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+6368], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+6400], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+6432], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+6464], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+6496], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+6528], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+6560], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+6592], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+6624], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
call {vg_p384_proto_plane}
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+6656], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+6688], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+6720], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+6752], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+6784], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+6816], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+6848], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+6880], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+6912], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+6944], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+6976], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+7008], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+7040], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+7072], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+7104], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+7136], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+7168], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+7200], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+7232], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+7264], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+7296], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+7328], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+7360], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+7392], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+7424], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+7456], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+7488], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+7520], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+7552], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+7584], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+7616], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+7648], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
mov ebx, 94
101:
call {vg_p384_proto_plane}
sub ebx, 1
jnz 101b
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+4616], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+4648], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+4680], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+4712], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+4744], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+4776], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+4808], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+4840], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+4872], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+4904], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+4936], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+4968], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+5000], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+5032], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+5064], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+5096], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+5128], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+5160], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+5192], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+5224], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+5256], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+5288], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+5320], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+5352], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+5384], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+5416], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+5448], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+5480], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+5512], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+5544], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+5576], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+5608], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
call {vg_p384_proto_plane}
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+5640], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+5672], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+5704], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+5736], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+5768], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+5800], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+5832], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+5864], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+5896], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+5928], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+5960], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+5992], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+6024], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+6056], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+6088], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+6120], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+6152], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+6184], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+6216], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+6248], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+6280], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+6312], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+6344], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+6376], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+6408], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+6440], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+6472], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+6504], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+6536], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+6568], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+6600], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+6632], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
call {vg_p384_proto_plane}
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+6664], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+6696], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+6728], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+6760], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+6792], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+6824], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+6856], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+6888], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+6920], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+6952], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+6984], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+7016], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+7048], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+7080], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+7112], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+7144], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+7176], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+7208], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+7240], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+7272], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+7304], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+7336], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+7368], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+7400], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+7432], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+7464], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+7496], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+7528], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+7560], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+7592], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+7624], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+7656], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
mov ebx, 94
102:
call {vg_p384_proto_plane}
sub ebx, 1
jnz 102b
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+4624], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+4656], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+4688], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+4720], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+4752], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+4784], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+4816], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+4848], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+4880], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+4912], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+4944], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+4976], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+5008], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+5040], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+5072], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+5104], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+5136], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+5168], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+5200], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+5232], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+5264], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+5296], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+5328], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+5360], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+5392], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+5424], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+5456], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+5488], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+5520], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+5552], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+5584], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+5616], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
call {vg_p384_proto_plane}
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+5648], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+5680], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+5712], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+5744], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+5776], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+5808], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+5840], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+5872], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+5904], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+5936], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+5968], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+6000], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+6032], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+6064], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+6096], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+6128], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+6160], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+6192], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+6224], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+6256], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+6288], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+6320], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+6352], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+6384], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+6416], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+6448], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+6480], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+6512], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+6544], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+6576], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+6608], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+6640], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
call {vg_p384_proto_plane}
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+6672], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+6704], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+6736], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+6768], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+6800], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+6832], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+6864], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+6896], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+6928], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+6960], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+6992], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+7024], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+7056], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+7088], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+7120], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+7152], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+7184], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+7216], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+7248], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+7280], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+7312], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+7344], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+7376], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+7408], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+7440], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+7472], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+7504], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+7536], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+7568], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+7600], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+7632], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+7664], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
mov ebx, 94
103:
call {vg_p384_proto_plane}
sub ebx, 1
jnz 103b
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+4632], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+4664], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+4696], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+4728], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+4760], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+4792], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+4824], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+4856], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+4888], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+4920], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+4952], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+4984], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+5016], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+5048], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+5080], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+5112], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+5144], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+5176], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+5208], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+5240], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+5272], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+5304], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+5336], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+5368], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+5400], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+5432], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+5464], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+5496], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+5528], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+5560], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+5592], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+5624], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
call {vg_p384_proto_plane}
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+5656], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+5688], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+5720], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+5752], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+5784], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+5816], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+5848], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+5880], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+5912], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+5944], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+5976], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+6008], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+6040], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+6072], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+6104], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+6136], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+6168], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+6200], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+6232], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+6264], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+6296], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+6328], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+6360], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+6392], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+6424], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+6456], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+6488], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+6520], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+6552], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+6584], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+6616], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+6648], rax
vmovdqu64 ymm0, ymmword ptr [rdi+4096]
vmovdqu64 ymm1, ymmword ptr [rdi+4128]
vmovdqu64 ymm2, ymmword ptr [rdi+4160]
vmovdqu64 ymm3, ymmword ptr [rdi+4192]
vmovdqu64 ymm4, ymmword ptr [rdi+4224]
vmovdqu64 ymm5, ymmword ptr [rdi+4256]
vmovdqu64 ymm6, ymmword ptr [rdi+4288]
vmovdqu64 ymm7, ymmword ptr [rdi+4320]
call {vg_p384_proto_plane}
vmovdqu64 ymmword ptr [rdi+4096], ymm0
vmovdqu64 ymmword ptr [rdi+4128], ymm1
vmovdqu64 ymmword ptr [rdi+4160], ymm2
vmovdqu64 ymmword ptr [rdi+4192], ymm3
vmovdqu64 ymmword ptr [rdi+4224], ymm4
vmovdqu64 ymmword ptr [rdi+4256], ymm5
vmovdqu64 ymmword ptr [rdi+4288], ymm6
vmovdqu64 ymmword ptr [rdi+4320], ymm7
mov rax, qword ptr [rdi+4096]
mov qword ptr [rdi+6680], rax
mov rax, qword ptr [rdi+4128]
mov qword ptr [rdi+6712], rax
mov rax, qword ptr [rdi+4160]
mov qword ptr [rdi+6744], rax
mov rax, qword ptr [rdi+4192]
mov qword ptr [rdi+6776], rax
mov rax, qword ptr [rdi+4224]
mov qword ptr [rdi+6808], rax
mov rax, qword ptr [rdi+4256]
mov qword ptr [rdi+6840], rax
mov rax, qword ptr [rdi+4288]
mov qword ptr [rdi+6872], rax
mov rax, qword ptr [rdi+4320]
mov qword ptr [rdi+6904], rax
mov rax, qword ptr [rdi+4104]
mov qword ptr [rdi+6936], rax
mov rax, qword ptr [rdi+4136]
mov qword ptr [rdi+6968], rax
mov rax, qword ptr [rdi+4168]
mov qword ptr [rdi+7000], rax
mov rax, qword ptr [rdi+4200]
mov qword ptr [rdi+7032], rax
mov rax, qword ptr [rdi+4232]
mov qword ptr [rdi+7064], rax
mov rax, qword ptr [rdi+4264]
mov qword ptr [rdi+7096], rax
mov rax, qword ptr [rdi+4296]
mov qword ptr [rdi+7128], rax
mov rax, qword ptr [rdi+4328]
mov qword ptr [rdi+7160], rax
mov rax, qword ptr [rdi+4112]
mov qword ptr [rdi+7192], rax
mov rax, qword ptr [rdi+4144]
mov qword ptr [rdi+7224], rax
mov rax, qword ptr [rdi+4176]
mov qword ptr [rdi+7256], rax
mov rax, qword ptr [rdi+4208]
mov qword ptr [rdi+7288], rax
mov rax, qword ptr [rdi+4240]
mov qword ptr [rdi+7320], rax
mov rax, qword ptr [rdi+4272]
mov qword ptr [rdi+7352], rax
mov rax, qword ptr [rdi+4304]
mov qword ptr [rdi+7384], rax
mov rax, qword ptr [rdi+4336]
mov qword ptr [rdi+7416], rax
mov rax, qword ptr [rdi+4120]
mov qword ptr [rdi+7448], rax
mov rax, qword ptr [rdi+4152]
mov qword ptr [rdi+7480], rax
mov rax, qword ptr [rdi+4184]
mov qword ptr [rdi+7512], rax
mov rax, qword ptr [rdi+4216]
mov qword ptr [rdi+7544], rax
mov rax, qword ptr [rdi+4248]
mov qword ptr [rdi+7576], rax
mov rax, qword ptr [rdi+4280]
mov qword ptr [rdi+7608], rax
mov rax, qword ptr [rdi+4312]
mov qword ptr [rdi+7640], rax
mov rax, qword ptr [rdi+4344]
mov qword ptr [rdi+7672], rax
vmovdqu64 ymm0, ymmword ptr [rdi+5376]
mov eax, 1
kmovw k1, eax
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+5120]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+4608]{{1to4}}
mov eax, 2
kmovw k2, eax
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+5128]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+4616]{{1to4}}
mov eax, 4
kmovw k3, eax
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+5136]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+4624]{{1to4}}
mov eax, 8
kmovw k4, eax
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+5144]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+4632]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4000]
vmovdqu64 ymm8, ymmword ptr [rdi+6400]
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+6144]{{1to4}}
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+5632]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+6152]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+5640]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+6160]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+5648]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+6168]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+5656]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+4000]
vmovdqu64 ymm1, ymmword ptr [rdi+5408]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+5152]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+4640]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+5160]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+4648]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+5168]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+4656]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+5176]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+4664]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4032]
vmovdqu64 ymm9, ymmword ptr [rdi+6432]
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+6176]{{1to4}}
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+5664]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+6184]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+5672]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+6192]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+5680]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+6200]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+5688]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+4032]
vmovdqu64 ymm2, ymmword ptr [rdi+5440]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+5184]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+4672]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+5192]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+4680]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+5200]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+4688]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+5208]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+4696]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4064]
vmovdqu64 ymm10, ymmword ptr [rdi+6464]
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+6208]{{1to4}}
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+5696]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+6216]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+5704]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+6224]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+5712]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+6232]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+5720]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+4064]
vmovdqu64 ymm3, ymmword ptr [rdi+5472]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+5216]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+4704]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+5224]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+4712]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+5232]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+4720]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+5240]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+4728]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4096]
vmovdqu64 ymm11, ymmword ptr [rdi+6496]
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+6240]{{1to4}}
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+5728]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+6248]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+5736]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+6256]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+5744]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+6264]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+5752]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+4096]
vmovdqu64 ymm4, ymmword ptr [rdi+5504]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+5248]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+4736]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+5256]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+4744]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+5264]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+4752]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+5272]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+4760]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4128]
vmovdqu64 ymm12, ymmword ptr [rdi+6528]
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+6272]{{1to4}}
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+5760]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+6280]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+5768]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+6288]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+5776]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+6296]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+5784]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+4128]
vmovdqu64 ymm5, ymmword ptr [rdi+5536]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+5280]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+4768]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+5288]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+4776]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+5296]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+4784]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+5304]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+4792]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4160]
vmovdqu64 ymm13, ymmword ptr [rdi+6560]
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+6304]{{1to4}}
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+5792]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+6312]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+5800]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+6320]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+5808]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+6328]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+5816]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+4160]
vmovdqu64 ymm6, ymmword ptr [rdi+5568]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+5312]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+4800]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+5320]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+4808]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+5328]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+4816]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+5336]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+4824]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4192]
vmovdqu64 ymm14, ymmword ptr [rdi+6592]
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+6336]{{1to4}}
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+5824]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+6344]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+5832]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+6352]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+5840]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+6360]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+5848]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+4192]
vmovdqu64 ymm7, ymmword ptr [rdi+5600]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+5344]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+4832]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+5352]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+4840]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+5360]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+4848]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+5368]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+4856]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4224]
vmovdqu64 ymm15, ymmword ptr [rdi+6624]
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+6368]{{1to4}}
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+5856]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+6376]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+5864]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+6384]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+5872]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+6392]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+5880]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+4224]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7680], ymm0
vmovdqu64 ymmword ptr [rdi+7712], ymm1
vmovdqu64 ymmword ptr [rdi+7744], ymm2
vmovdqu64 ymmword ptr [rdi+7776], ymm3
vmovdqu64 ymmword ptr [rdi+7808], ymm4
vmovdqu64 ymmword ptr [rdi+7840], ymm5
vmovdqu64 ymmword ptr [rdi+7872], ymm6
vmovdqu64 ymmword ptr [rdi+7904], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7680]
vmovdqu64 ymm8, ymmword ptr [rdi+6912]
vmovdqu64 ymm1, ymmword ptr [rdi+7712]
vmovdqu64 ymm9, ymmword ptr [rdi+6944]
vmovdqu64 ymm2, ymmword ptr [rdi+7744]
vmovdqu64 ymm10, ymmword ptr [rdi+6976]
vmovdqu64 ymm3, ymmword ptr [rdi+7776]
vmovdqu64 ymm11, ymmword ptr [rdi+7008]
vmovdqu64 ymm4, ymmword ptr [rdi+7808]
vmovdqu64 ymm12, ymmword ptr [rdi+7040]
vmovdqu64 ymm5, ymmword ptr [rdi+7840]
vmovdqu64 ymm13, ymmword ptr [rdi+7072]
vmovdqu64 ymm6, ymmword ptr [rdi+7872]
vmovdqu64 ymm14, ymmword ptr [rdi+7104]
vmovdqu64 ymm7, ymmword ptr [rdi+7904]
vmovdqu64 ymm15, ymmword ptr [rdi+7136]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7680], ymm0
vmovdqu64 ymmword ptr [rdi+7712], ymm1
vmovdqu64 ymmword ptr [rdi+7744], ymm2
vmovdqu64 ymmword ptr [rdi+7776], ymm3
vmovdqu64 ymmword ptr [rdi+7808], ymm4
vmovdqu64 ymmword ptr [rdi+7840], ymm5
vmovdqu64 ymmword ptr [rdi+7872], ymm6
vmovdqu64 ymmword ptr [rdi+7904], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+5376]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+4608]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+4616]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+4624]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+4632]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4256]
vmovdqu64 ymm8, ymmword ptr [rdi+7680]
vmovdqu64 ymm1, ymmword ptr [rdi+5408]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+4640]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+4648]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+4656]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+4664]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4288]
vmovdqu64 ymm9, ymmword ptr [rdi+7712]
vmovdqu64 ymm2, ymmword ptr [rdi+5440]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+4672]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+4680]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+4688]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+4696]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4320]
vmovdqu64 ymm10, ymmword ptr [rdi+7744]
vmovdqu64 ymm3, ymmword ptr [rdi+5472]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+4704]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+4712]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+4720]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+4728]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4352]
vmovdqu64 ymm11, ymmword ptr [rdi+7776]
vmovdqu64 ymm4, ymmword ptr [rdi+5504]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+4736]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+4744]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+4752]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+4760]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4384]
vmovdqu64 ymm12, ymmword ptr [rdi+7808]
vmovdqu64 ymm5, ymmword ptr [rdi+5536]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+4768]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+4776]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+4784]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+4792]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4416]
vmovdqu64 ymm13, ymmword ptr [rdi+7840]
vmovdqu64 ymm6, ymmword ptr [rdi+5568]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+4800]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+4808]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+4816]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+4824]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4448]
vmovdqu64 ymm14, ymmword ptr [rdi+7872]
vmovdqu64 ymm7, ymmword ptr [rdi+5600]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+4832]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+4840]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+4848]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+4856]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4480]
vmovdqu64 ymm15, ymmword ptr [rdi+7904]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7936], ymm0
vmovdqu64 ymmword ptr [rdi+7968], ymm1
vmovdqu64 ymmword ptr [rdi+8000], ymm2
vmovdqu64 ymmword ptr [rdi+8032], ymm3
vmovdqu64 ymmword ptr [rdi+8064], ymm4
vmovdqu64 ymmword ptr [rdi+8096], ymm5
vmovdqu64 ymmword ptr [rdi+8128], ymm6
vmovdqu64 ymmword ptr [rdi+8160], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+5120]
vmovdqu64 ymm8, ymmword ptr [rdi+7680]
vmovdqu64 ymm1, ymmword ptr [rdi+5152]
vmovdqu64 ymm9, ymmword ptr [rdi+7712]
vmovdqu64 ymm2, ymmword ptr [rdi+5184]
vmovdqu64 ymm10, ymmword ptr [rdi+7744]
vmovdqu64 ymm3, ymmword ptr [rdi+5216]
vmovdqu64 ymm11, ymmword ptr [rdi+7776]
vmovdqu64 ymm4, ymmword ptr [rdi+5248]
vmovdqu64 ymm12, ymmword ptr [rdi+7808]
vmovdqu64 ymm5, ymmword ptr [rdi+5280]
vmovdqu64 ymm13, ymmword ptr [rdi+7840]
vmovdqu64 ymm6, ymmword ptr [rdi+5312]
vmovdqu64 ymm14, ymmword ptr [rdi+7872]
vmovdqu64 ymm7, ymmword ptr [rdi+5344]
vmovdqu64 ymm15, ymmword ptr [rdi+7904]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8192], ymm0
vmovdqu64 ymmword ptr [rdi+8224], ymm1
vmovdqu64 ymmword ptr [rdi+8256], ymm2
vmovdqu64 ymmword ptr [rdi+8288], ymm3
vmovdqu64 ymmword ptr [rdi+8320], ymm4
vmovdqu64 ymmword ptr [rdi+8352], ymm5
vmovdqu64 ymmword ptr [rdi+8384], ymm6
vmovdqu64 ymmword ptr [rdi+8416], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+4608]
vmovdqu64 ymm8, ymmword ptr [rdi+7680]
vmovdqu64 ymm1, ymmword ptr [rdi+4640]
vmovdqu64 ymm9, ymmword ptr [rdi+7712]
vmovdqu64 ymm2, ymmword ptr [rdi+4672]
vmovdqu64 ymm10, ymmword ptr [rdi+7744]
vmovdqu64 ymm3, ymmword ptr [rdi+4704]
vmovdqu64 ymm11, ymmword ptr [rdi+7776]
vmovdqu64 ymm4, ymmword ptr [rdi+4736]
vmovdqu64 ymm12, ymmword ptr [rdi+7808]
vmovdqu64 ymm5, ymmword ptr [rdi+4768]
vmovdqu64 ymm13, ymmword ptr [rdi+7840]
vmovdqu64 ymm6, ymmword ptr [rdi+4800]
vmovdqu64 ymm14, ymmword ptr [rdi+7872]
vmovdqu64 ymm7, ymmword ptr [rdi+4832]
vmovdqu64 ymm15, ymmword ptr [rdi+7904]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7680], ymm0
vmovdqu64 ymmword ptr [rdi+7712], ymm1
vmovdqu64 ymmword ptr [rdi+7744], ymm2
vmovdqu64 ymmword ptr [rdi+7776], ymm3
vmovdqu64 ymmword ptr [rdi+7808], ymm4
vmovdqu64 ymmword ptr [rdi+7840], ymm5
vmovdqu64 ymmword ptr [rdi+7872], ymm6
vmovdqu64 ymmword ptr [rdi+7904], ymm7
vpxorq ymm0, ymm0, ymm0
vpbroadcastq ymm16, qword ptr [rdi+8192]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k1}}, ymm0, ymm17
vpbroadcastq ymm18, qword ptr [rdi+8200]
vpsllq ymm19, ymm18, 2
vpaddq ymm0 {{k2}}, ymm0, ymm19
vpbroadcastq ymm20, qword ptr [rdi+8208]
vpsllq ymm21, ymm20, 2
vpaddq ymm0 {{k3}}, ymm0, ymm21
vpbroadcastq ymm22, qword ptr [rdi+8216]
vpsllq ymm23, ymm22, 2
vpaddq ymm0 {{k4}}, ymm0, ymm23
vmovdqu64 ymm8, ymmword ptr [rdi+7936]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+7680]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+7688]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+7696]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+7704]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpbroadcastq ymm24, qword ptr [rdi+8224]
vpsllq ymm25, ymm24, 2
vpaddq ymm1 {{k1}}, ymm1, ymm25
vpbroadcastq ymm26, qword ptr [rdi+8232]
vpsllq ymm27, ymm26, 2
vpaddq ymm1 {{k2}}, ymm1, ymm27
vpbroadcastq ymm28, qword ptr [rdi+8240]
vpsllq ymm29, ymm28, 2
vpaddq ymm1 {{k3}}, ymm1, ymm29
vpbroadcastq ymm30, qword ptr [rdi+8248]
vpsllq ymm31, ymm30, 2
vpaddq ymm1 {{k4}}, ymm1, ymm31
vmovdqu64 ymm9, ymmword ptr [rdi+7968]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+7712]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+7720]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+7728]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+7736]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpbroadcastq ymm16, qword ptr [rdi+8256]
vpsllq ymm17, ymm16, 2
vpaddq ymm2 {{k1}}, ymm2, ymm17
vpbroadcastq ymm18, qword ptr [rdi+8264]
vpsllq ymm19, ymm18, 2
vpaddq ymm2 {{k2}}, ymm2, ymm19
vpbroadcastq ymm20, qword ptr [rdi+8272]
vpsllq ymm21, ymm20, 2
vpaddq ymm2 {{k3}}, ymm2, ymm21
vpbroadcastq ymm22, qword ptr [rdi+8280]
vpsllq ymm23, ymm22, 2
vpaddq ymm2 {{k4}}, ymm2, ymm23
vmovdqu64 ymm10, ymmword ptr [rdi+8000]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+7744]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+7752]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+7760]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+7768]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpbroadcastq ymm24, qword ptr [rdi+8288]
vpsllq ymm25, ymm24, 2
vpaddq ymm3 {{k1}}, ymm3, ymm25
vpbroadcastq ymm26, qword ptr [rdi+8296]
vpsllq ymm27, ymm26, 2
vpaddq ymm3 {{k2}}, ymm3, ymm27
vpbroadcastq ymm28, qword ptr [rdi+8304]
vpsllq ymm29, ymm28, 2
vpaddq ymm3 {{k3}}, ymm3, ymm29
vpbroadcastq ymm30, qword ptr [rdi+8312]
vpsllq ymm31, ymm30, 2
vpaddq ymm3 {{k4}}, ymm3, ymm31
vmovdqu64 ymm11, ymmword ptr [rdi+8032]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+7776]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+7784]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+7792]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+7800]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpbroadcastq ymm16, qword ptr [rdi+8320]
vpsllq ymm17, ymm16, 2
vpaddq ymm4 {{k1}}, ymm4, ymm17
vpbroadcastq ymm18, qword ptr [rdi+8328]
vpsllq ymm19, ymm18, 2
vpaddq ymm4 {{k2}}, ymm4, ymm19
vpbroadcastq ymm20, qword ptr [rdi+8336]
vpsllq ymm21, ymm20, 2
vpaddq ymm4 {{k3}}, ymm4, ymm21
vpbroadcastq ymm22, qword ptr [rdi+8344]
vpsllq ymm23, ymm22, 2
vpaddq ymm4 {{k4}}, ymm4, ymm23
vmovdqu64 ymm12, ymmword ptr [rdi+8064]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+7808]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+7816]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+7824]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+7832]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpbroadcastq ymm24, qword ptr [rdi+8352]
vpsllq ymm25, ymm24, 2
vpaddq ymm5 {{k1}}, ymm5, ymm25
vpbroadcastq ymm26, qword ptr [rdi+8360]
vpsllq ymm27, ymm26, 2
vpaddq ymm5 {{k2}}, ymm5, ymm27
vpbroadcastq ymm28, qword ptr [rdi+8368]
vpsllq ymm29, ymm28, 2
vpaddq ymm5 {{k3}}, ymm5, ymm29
vpbroadcastq ymm30, qword ptr [rdi+8376]
vpsllq ymm31, ymm30, 2
vpaddq ymm5 {{k4}}, ymm5, ymm31
vmovdqu64 ymm13, ymmword ptr [rdi+8096]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+7840]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+7848]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+7856]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+7864]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpbroadcastq ymm16, qword ptr [rdi+8384]
vpsllq ymm17, ymm16, 2
vpaddq ymm6 {{k1}}, ymm6, ymm17
vpbroadcastq ymm18, qword ptr [rdi+8392]
vpsllq ymm19, ymm18, 2
vpaddq ymm6 {{k2}}, ymm6, ymm19
vpbroadcastq ymm20, qword ptr [rdi+8400]
vpsllq ymm21, ymm20, 2
vpaddq ymm6 {{k3}}, ymm6, ymm21
vpbroadcastq ymm22, qword ptr [rdi+8408]
vpsllq ymm23, ymm22, 2
vpaddq ymm6 {{k4}}, ymm6, ymm23
vmovdqu64 ymm14, ymmword ptr [rdi+8128]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+7872]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+7880]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+7888]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+7896]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpbroadcastq ymm24, qword ptr [rdi+8416]
vpsllq ymm25, ymm24, 2
vpaddq ymm7 {{k1}}, ymm7, ymm25
vpbroadcastq ymm26, qword ptr [rdi+8424]
vpsllq ymm27, ymm26, 2
vpaddq ymm7 {{k2}}, ymm7, ymm27
vpbroadcastq ymm28, qword ptr [rdi+8432]
vpsllq ymm29, ymm28, 2
vpaddq ymm7 {{k3}}, ymm7, ymm29
vpbroadcastq ymm30, qword ptr [rdi+8440]
vpsllq ymm31, ymm30, 2
vpaddq ymm7 {{k4}}, ymm7, ymm31
vmovdqu64 ymm15, ymmword ptr [rdi+8160]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+7904]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+7912]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+7920]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+7928]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8448], ymm0
vmovdqu64 ymmword ptr [rdi+8480], ymm1
vmovdqu64 ymmword ptr [rdi+8512], ymm2
vmovdqu64 ymmword ptr [rdi+8544], ymm3
vmovdqu64 ymmword ptr [rdi+8576], ymm4
vmovdqu64 ymmword ptr [rdi+8608], ymm5
vmovdqu64 ymmword ptr [rdi+8640], ymm6
vmovdqu64 ymmword ptr [rdi+8672], ymm7
vpxorq ymm0, ymm0, ymm0
vpbroadcastq ymm16, qword ptr [rdi+8192]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k1}}, ymm0, ymm17
vpbroadcastq ymm18, qword ptr [rdi+8200]
vpsllq ymm19, ymm18, 2
vpaddq ymm0 {{k2}}, ymm0, ymm19
vpbroadcastq ymm20, qword ptr [rdi+8208]
vpsllq ymm21, ymm20, 2
vpaddq ymm0 {{k3}}, ymm0, ymm21
vpbroadcastq ymm22, qword ptr [rdi+8216]
vpsllq ymm23, ymm22, 2
vpaddq ymm0 {{k4}}, ymm0, ymm23
vmovdqu64 ymm8, ymmword ptr [rdi+7936]
vpxorq ymm1, ymm1, ymm1
vpbroadcastq ymm24, qword ptr [rdi+8224]
vpsllq ymm25, ymm24, 2
vpaddq ymm1 {{k1}}, ymm1, ymm25
vpbroadcastq ymm26, qword ptr [rdi+8232]
vpsllq ymm27, ymm26, 2
vpaddq ymm1 {{k2}}, ymm1, ymm27
vpbroadcastq ymm28, qword ptr [rdi+8240]
vpsllq ymm29, ymm28, 2
vpaddq ymm1 {{k3}}, ymm1, ymm29
vpbroadcastq ymm30, qword ptr [rdi+8248]
vpsllq ymm31, ymm30, 2
vpaddq ymm1 {{k4}}, ymm1, ymm31
vmovdqu64 ymm9, ymmword ptr [rdi+7968]
vpxorq ymm2, ymm2, ymm2
vpbroadcastq ymm16, qword ptr [rdi+8256]
vpsllq ymm17, ymm16, 2
vpaddq ymm2 {{k1}}, ymm2, ymm17
vpbroadcastq ymm18, qword ptr [rdi+8264]
vpsllq ymm19, ymm18, 2
vpaddq ymm2 {{k2}}, ymm2, ymm19
vpbroadcastq ymm20, qword ptr [rdi+8272]
vpsllq ymm21, ymm20, 2
vpaddq ymm2 {{k3}}, ymm2, ymm21
vpbroadcastq ymm22, qword ptr [rdi+8280]
vpsllq ymm23, ymm22, 2
vpaddq ymm2 {{k4}}, ymm2, ymm23
vmovdqu64 ymm10, ymmword ptr [rdi+8000]
vpxorq ymm3, ymm3, ymm3
vpbroadcastq ymm24, qword ptr [rdi+8288]
vpsllq ymm25, ymm24, 2
vpaddq ymm3 {{k1}}, ymm3, ymm25
vpbroadcastq ymm26, qword ptr [rdi+8296]
vpsllq ymm27, ymm26, 2
vpaddq ymm3 {{k2}}, ymm3, ymm27
vpbroadcastq ymm28, qword ptr [rdi+8304]
vpsllq ymm29, ymm28, 2
vpaddq ymm3 {{k3}}, ymm3, ymm29
vpbroadcastq ymm30, qword ptr [rdi+8312]
vpsllq ymm31, ymm30, 2
vpaddq ymm3 {{k4}}, ymm3, ymm31
vmovdqu64 ymm11, ymmword ptr [rdi+8032]
vpxorq ymm4, ymm4, ymm4
vpbroadcastq ymm16, qword ptr [rdi+8320]
vpsllq ymm17, ymm16, 2
vpaddq ymm4 {{k1}}, ymm4, ymm17
vpbroadcastq ymm18, qword ptr [rdi+8328]
vpsllq ymm19, ymm18, 2
vpaddq ymm4 {{k2}}, ymm4, ymm19
vpbroadcastq ymm20, qword ptr [rdi+8336]
vpsllq ymm21, ymm20, 2
vpaddq ymm4 {{k3}}, ymm4, ymm21
vpbroadcastq ymm22, qword ptr [rdi+8344]
vpsllq ymm23, ymm22, 2
vpaddq ymm4 {{k4}}, ymm4, ymm23
vmovdqu64 ymm12, ymmword ptr [rdi+8064]
vpxorq ymm5, ymm5, ymm5
vpbroadcastq ymm24, qword ptr [rdi+8352]
vpsllq ymm25, ymm24, 2
vpaddq ymm5 {{k1}}, ymm5, ymm25
vpbroadcastq ymm26, qword ptr [rdi+8360]
vpsllq ymm27, ymm26, 2
vpaddq ymm5 {{k2}}, ymm5, ymm27
vpbroadcastq ymm28, qword ptr [rdi+8368]
vpsllq ymm29, ymm28, 2
vpaddq ymm5 {{k3}}, ymm5, ymm29
vpbroadcastq ymm30, qword ptr [rdi+8376]
vpsllq ymm31, ymm30, 2
vpaddq ymm5 {{k4}}, ymm5, ymm31
vmovdqu64 ymm13, ymmword ptr [rdi+8096]
vpxorq ymm6, ymm6, ymm6
vpbroadcastq ymm16, qword ptr [rdi+8384]
vpsllq ymm17, ymm16, 2
vpaddq ymm6 {{k1}}, ymm6, ymm17
vpbroadcastq ymm18, qword ptr [rdi+8392]
vpsllq ymm19, ymm18, 2
vpaddq ymm6 {{k2}}, ymm6, ymm19
vpbroadcastq ymm20, qword ptr [rdi+8400]
vpsllq ymm21, ymm20, 2
vpaddq ymm6 {{k3}}, ymm6, ymm21
vpbroadcastq ymm22, qword ptr [rdi+8408]
vpsllq ymm23, ymm22, 2
vpaddq ymm6 {{k4}}, ymm6, ymm23
vmovdqu64 ymm14, ymmword ptr [rdi+8128]
vpxorq ymm7, ymm7, ymm7
vpbroadcastq ymm24, qword ptr [rdi+8416]
vpsllq ymm25, ymm24, 2
vpaddq ymm7 {{k1}}, ymm7, ymm25
vpbroadcastq ymm26, qword ptr [rdi+8424]
vpsllq ymm27, ymm26, 2
vpaddq ymm7 {{k2}}, ymm7, ymm27
vpbroadcastq ymm28, qword ptr [rdi+8432]
vpsllq ymm29, ymm28, 2
vpaddq ymm7 {{k3}}, ymm7, ymm29
vpbroadcastq ymm30, qword ptr [rdi+8440]
vpsllq ymm31, ymm30, 2
vpaddq ymm7 {{k4}}, ymm7, ymm31
vmovdqu64 ymm15, ymmword ptr [rdi+8160]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8704], ymm0
vmovdqu64 ymmword ptr [rdi+8736], ymm1
vmovdqu64 ymmword ptr [rdi+8768], ymm2
vmovdqu64 ymmword ptr [rdi+8800], ymm3
vmovdqu64 ymmword ptr [rdi+8832], ymm4
vmovdqu64 ymmword ptr [rdi+8864], ymm5
vmovdqu64 ymmword ptr [rdi+8896], ymm6
vmovdqu64 ymmword ptr [rdi+8928], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7680]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8192]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+7936]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8200]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+7944]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8208]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+7952]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8216]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+7960]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+7712]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8224]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+7968]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8232]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+7976]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8240]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+7984]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8248]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+7992]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+7744]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8256]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8000]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8264]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8008]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8272]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8016]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8280]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8024]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+7776]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8288]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8032]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8296]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8040]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8304]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8048]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8312]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8056]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+7808]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8320]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8064]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8328]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8072]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8336]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8080]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8344]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8088]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+7840]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8352]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8096]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8360]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8104]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8368]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8112]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8376]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8120]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+7872]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8384]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8128]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8392]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8136]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8400]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8144]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8408]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8152]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+7904]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8416]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8160]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8424]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8168]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8432]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8176]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8440]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8184]{{1to4}}
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+8960], ymm0
vmovdqu64 ymmword ptr [rdi+8992], ymm1
vmovdqu64 ymmword ptr [rdi+9024], ymm2
vmovdqu64 ymmword ptr [rdi+9056], ymm3
vmovdqu64 ymmword ptr [rdi+9088], ymm4
vmovdqu64 ymmword ptr [rdi+9120], ymm5
vmovdqu64 ymmword ptr [rdi+9152], ymm6
vmovdqu64 ymmword ptr [rdi+9184], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+7680]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+7712]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+7744]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+7776]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+7808]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+7840]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+7872]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+7904]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7680], ymm0
vmovdqu64 ymmword ptr [rdi+7712], ymm1
vmovdqu64 ymmword ptr [rdi+7744], ymm2
vmovdqu64 ymmword ptr [rdi+7776], ymm3
vmovdqu64 ymmword ptr [rdi+7808], ymm4
vmovdqu64 ymmword ptr [rdi+7840], ymm5
vmovdqu64 ymmword ptr [rdi+7872], ymm6
vmovdqu64 ymmword ptr [rdi+7904], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+7936]
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+8192]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+8200]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+8208]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+8216]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+4256]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+7968]
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+8224]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+8232]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+8240]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+8248]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+4288]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+8000]
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+8256]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+8264]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+8272]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+8280]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+4320]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+8032]
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+8288]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+8296]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+8304]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+8312]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+4352]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+8064]
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+8320]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+8328]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+8336]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+8344]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+4384]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+8096]
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+8352]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+8360]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+8368]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+8376]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+4416]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+8128]
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+8384]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+8392]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+8400]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+8408]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+4448]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+8160]
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+8416]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+8424]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+8432]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+8440]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+4480]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7936], ymm0
vmovdqu64 ymmword ptr [rdi+7968], ymm1
vmovdqu64 ymmword ptr [rdi+8000], ymm2
vmovdqu64 ymmword ptr [rdi+8032], ymm3
vmovdqu64 ymmword ptr [rdi+8064], ymm4
vmovdqu64 ymmword ptr [rdi+8096], ymm5
vmovdqu64 ymmword ptr [rdi+8128], ymm6
vmovdqu64 ymmword ptr [rdi+8160], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7424]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+6656]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+6664]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+6672]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+6680]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4256]
vmovdqu64 ymm8, ymmword ptr [rdi+4864]
vmovdqu64 ymm1, ymmword ptr [rdi+7456]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+6688]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+6696]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+6704]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+6712]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4288]
vmovdqu64 ymm9, ymmword ptr [rdi+4896]
vmovdqu64 ymm2, ymmword ptr [rdi+7488]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+6720]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+6728]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+6736]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+6744]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4320]
vmovdqu64 ymm10, ymmword ptr [rdi+4928]
vmovdqu64 ymm3, ymmword ptr [rdi+7520]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+6752]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+6760]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+6768]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+6776]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4352]
vmovdqu64 ymm11, ymmword ptr [rdi+4960]
vmovdqu64 ymm4, ymmword ptr [rdi+7552]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+6784]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+6792]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+6800]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+6808]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4384]
vmovdqu64 ymm12, ymmword ptr [rdi+4992]
vmovdqu64 ymm5, ymmword ptr [rdi+7584]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+6816]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+6824]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+6832]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+6840]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4416]
vmovdqu64 ymm13, ymmword ptr [rdi+5024]
vmovdqu64 ymm6, ymmword ptr [rdi+7616]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+6848]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+6856]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+6864]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+6872]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4448]
vmovdqu64 ymm14, ymmword ptr [rdi+5056]
vmovdqu64 ymm7, ymmword ptr [rdi+7648]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+6880]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+6888]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+6896]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+6904]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4480]
vmovdqu64 ymm15, ymmword ptr [rdi+5088]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8192], ymm0
vmovdqu64 ymmword ptr [rdi+8224], ymm1
vmovdqu64 ymmword ptr [rdi+8256], ymm2
vmovdqu64 ymmword ptr [rdi+8288], ymm3
vmovdqu64 ymmword ptr [rdi+8320], ymm4
vmovdqu64 ymmword ptr [rdi+8352], ymm5
vmovdqu64 ymmword ptr [rdi+8384], ymm6
vmovdqu64 ymmword ptr [rdi+8416], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7168]
vmovdqu64 ymm8, ymmword ptr [rdi+4864]
vmovdqu64 ymm1, ymmword ptr [rdi+7200]
vmovdqu64 ymm9, ymmword ptr [rdi+4896]
vmovdqu64 ymm2, ymmword ptr [rdi+7232]
vmovdqu64 ymm10, ymmword ptr [rdi+4928]
vmovdqu64 ymm3, ymmword ptr [rdi+7264]
vmovdqu64 ymm11, ymmword ptr [rdi+4960]
vmovdqu64 ymm4, ymmword ptr [rdi+7296]
vmovdqu64 ymm12, ymmword ptr [rdi+4992]
vmovdqu64 ymm5, ymmword ptr [rdi+7328]
vmovdqu64 ymm13, ymmword ptr [rdi+5024]
vmovdqu64 ymm6, ymmword ptr [rdi+7360]
vmovdqu64 ymm14, ymmword ptr [rdi+5056]
vmovdqu64 ymm7, ymmword ptr [rdi+7392]
vmovdqu64 ymm15, ymmword ptr [rdi+5088]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9216], ymm0
vmovdqu64 ymmword ptr [rdi+9248], ymm1
vmovdqu64 ymmword ptr [rdi+9280], ymm2
vmovdqu64 ymmword ptr [rdi+9312], ymm3
vmovdqu64 ymmword ptr [rdi+9344], ymm4
vmovdqu64 ymmword ptr [rdi+9376], ymm5
vmovdqu64 ymmword ptr [rdi+9408], ymm6
vmovdqu64 ymmword ptr [rdi+9440], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+6656]
vmovdqu64 ymm8, ymmword ptr [rdi+4864]
vmovdqu64 ymm1, ymmword ptr [rdi+6688]
vmovdqu64 ymm9, ymmword ptr [rdi+4896]
vmovdqu64 ymm2, ymmword ptr [rdi+6720]
vmovdqu64 ymm10, ymmword ptr [rdi+4928]
vmovdqu64 ymm3, ymmword ptr [rdi+6752]
vmovdqu64 ymm11, ymmword ptr [rdi+4960]
vmovdqu64 ymm4, ymmword ptr [rdi+6784]
vmovdqu64 ymm12, ymmword ptr [rdi+4992]
vmovdqu64 ymm5, ymmword ptr [rdi+6816]
vmovdqu64 ymm13, ymmword ptr [rdi+5024]
vmovdqu64 ymm6, ymmword ptr [rdi+6848]
vmovdqu64 ymm14, ymmword ptr [rdi+5056]
vmovdqu64 ymm7, ymmword ptr [rdi+6880]
vmovdqu64 ymm15, ymmword ptr [rdi+5088]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9472], ymm0
vmovdqu64 ymmword ptr [rdi+9504], ymm1
vmovdqu64 ymmword ptr [rdi+9536], ymm2
vmovdqu64 ymmword ptr [rdi+9568], ymm3
vmovdqu64 ymmword ptr [rdi+9600], ymm4
vmovdqu64 ymmword ptr [rdi+9632], ymm5
vmovdqu64 ymmword ptr [rdi+9664], ymm6
vmovdqu64 ymmword ptr [rdi+9696], ymm7
vpxorq ymm0, ymm0, ymm0
vpbroadcastq ymm16, qword ptr [rdi+9216]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k1}}, ymm0, ymm17
vpbroadcastq ymm18, qword ptr [rdi+9224]
vpsllq ymm19, ymm18, 2
vpaddq ymm0 {{k2}}, ymm0, ymm19
vpbroadcastq ymm20, qword ptr [rdi+9232]
vpsllq ymm21, ymm20, 2
vpaddq ymm0 {{k3}}, ymm0, ymm21
vpbroadcastq ymm22, qword ptr [rdi+9240]
vpsllq ymm23, ymm22, 2
vpaddq ymm0 {{k4}}, ymm0, ymm23
vmovdqu64 ymm8, ymmword ptr [rdi+9472]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+8192]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+8200]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+8208]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+8216]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpbroadcastq ymm24, qword ptr [rdi+9248]
vpsllq ymm25, ymm24, 2
vpaddq ymm1 {{k1}}, ymm1, ymm25
vpbroadcastq ymm26, qword ptr [rdi+9256]
vpsllq ymm27, ymm26, 2
vpaddq ymm1 {{k2}}, ymm1, ymm27
vpbroadcastq ymm28, qword ptr [rdi+9264]
vpsllq ymm29, ymm28, 2
vpaddq ymm1 {{k3}}, ymm1, ymm29
vpbroadcastq ymm30, qword ptr [rdi+9272]
vpsllq ymm31, ymm30, 2
vpaddq ymm1 {{k4}}, ymm1, ymm31
vmovdqu64 ymm9, ymmword ptr [rdi+9504]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+8224]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+8232]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+8240]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+8248]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpbroadcastq ymm16, qword ptr [rdi+9280]
vpsllq ymm17, ymm16, 2
vpaddq ymm2 {{k1}}, ymm2, ymm17
vpbroadcastq ymm18, qword ptr [rdi+9288]
vpsllq ymm19, ymm18, 2
vpaddq ymm2 {{k2}}, ymm2, ymm19
vpbroadcastq ymm20, qword ptr [rdi+9296]
vpsllq ymm21, ymm20, 2
vpaddq ymm2 {{k3}}, ymm2, ymm21
vpbroadcastq ymm22, qword ptr [rdi+9304]
vpsllq ymm23, ymm22, 2
vpaddq ymm2 {{k4}}, ymm2, ymm23
vmovdqu64 ymm10, ymmword ptr [rdi+9536]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+8256]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+8264]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+8272]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+8280]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpbroadcastq ymm24, qword ptr [rdi+9312]
vpsllq ymm25, ymm24, 2
vpaddq ymm3 {{k1}}, ymm3, ymm25
vpbroadcastq ymm26, qword ptr [rdi+9320]
vpsllq ymm27, ymm26, 2
vpaddq ymm3 {{k2}}, ymm3, ymm27
vpbroadcastq ymm28, qword ptr [rdi+9328]
vpsllq ymm29, ymm28, 2
vpaddq ymm3 {{k3}}, ymm3, ymm29
vpbroadcastq ymm30, qword ptr [rdi+9336]
vpsllq ymm31, ymm30, 2
vpaddq ymm3 {{k4}}, ymm3, ymm31
vmovdqu64 ymm11, ymmword ptr [rdi+9568]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+8288]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+8296]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+8304]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+8312]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpbroadcastq ymm16, qword ptr [rdi+9344]
vpsllq ymm17, ymm16, 2
vpaddq ymm4 {{k1}}, ymm4, ymm17
vpbroadcastq ymm18, qword ptr [rdi+9352]
vpsllq ymm19, ymm18, 2
vpaddq ymm4 {{k2}}, ymm4, ymm19
vpbroadcastq ymm20, qword ptr [rdi+9360]
vpsllq ymm21, ymm20, 2
vpaddq ymm4 {{k3}}, ymm4, ymm21
vpbroadcastq ymm22, qword ptr [rdi+9368]
vpsllq ymm23, ymm22, 2
vpaddq ymm4 {{k4}}, ymm4, ymm23
vmovdqu64 ymm12, ymmword ptr [rdi+9600]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+8320]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+8328]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+8336]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+8344]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpbroadcastq ymm24, qword ptr [rdi+9376]
vpsllq ymm25, ymm24, 2
vpaddq ymm5 {{k1}}, ymm5, ymm25
vpbroadcastq ymm26, qword ptr [rdi+9384]
vpsllq ymm27, ymm26, 2
vpaddq ymm5 {{k2}}, ymm5, ymm27
vpbroadcastq ymm28, qword ptr [rdi+9392]
vpsllq ymm29, ymm28, 2
vpaddq ymm5 {{k3}}, ymm5, ymm29
vpbroadcastq ymm30, qword ptr [rdi+9400]
vpsllq ymm31, ymm30, 2
vpaddq ymm5 {{k4}}, ymm5, ymm31
vmovdqu64 ymm13, ymmword ptr [rdi+9632]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+8352]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+8360]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+8368]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+8376]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpbroadcastq ymm16, qword ptr [rdi+9408]
vpsllq ymm17, ymm16, 2
vpaddq ymm6 {{k1}}, ymm6, ymm17
vpbroadcastq ymm18, qword ptr [rdi+9416]
vpsllq ymm19, ymm18, 2
vpaddq ymm6 {{k2}}, ymm6, ymm19
vpbroadcastq ymm20, qword ptr [rdi+9424]
vpsllq ymm21, ymm20, 2
vpaddq ymm6 {{k3}}, ymm6, ymm21
vpbroadcastq ymm22, qword ptr [rdi+9432]
vpsllq ymm23, ymm22, 2
vpaddq ymm6 {{k4}}, ymm6, ymm23
vmovdqu64 ymm14, ymmword ptr [rdi+9664]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+8384]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+8392]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+8400]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+8408]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpbroadcastq ymm24, qword ptr [rdi+9440]
vpsllq ymm25, ymm24, 2
vpaddq ymm7 {{k1}}, ymm7, ymm25
vpbroadcastq ymm26, qword ptr [rdi+9448]
vpsllq ymm27, ymm26, 2
vpaddq ymm7 {{k2}}, ymm7, ymm27
vpbroadcastq ymm28, qword ptr [rdi+9456]
vpsllq ymm29, ymm28, 2
vpaddq ymm7 {{k3}}, ymm7, ymm29
vpbroadcastq ymm30, qword ptr [rdi+9464]
vpsllq ymm31, ymm30, 2
vpaddq ymm7 {{k4}}, ymm7, ymm31
vmovdqu64 ymm15, ymmword ptr [rdi+9696]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+8416]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+8424]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+8432]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+8440]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9728], ymm0
vmovdqu64 ymmword ptr [rdi+9760], ymm1
vmovdqu64 ymmword ptr [rdi+9792], ymm2
vmovdqu64 ymmword ptr [rdi+9824], ymm3
vmovdqu64 ymmword ptr [rdi+9856], ymm4
vmovdqu64 ymmword ptr [rdi+9888], ymm5
vmovdqu64 ymmword ptr [rdi+9920], ymm6
vmovdqu64 ymmword ptr [rdi+9952], ymm7
vpxorq ymm0, ymm0, ymm0
vpbroadcastq ymm16, qword ptr [rdi+9216]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k1}}, ymm0, ymm17
vpbroadcastq ymm18, qword ptr [rdi+9224]
vpsllq ymm19, ymm18, 2
vpaddq ymm0 {{k2}}, ymm0, ymm19
vpbroadcastq ymm20, qword ptr [rdi+9232]
vpsllq ymm21, ymm20, 2
vpaddq ymm0 {{k3}}, ymm0, ymm21
vpbroadcastq ymm22, qword ptr [rdi+9240]
vpsllq ymm23, ymm22, 2
vpaddq ymm0 {{k4}}, ymm0, ymm23
vmovdqu64 ymm8, ymmword ptr [rdi+8192]
vpxorq ymm1, ymm1, ymm1
vpbroadcastq ymm24, qword ptr [rdi+9248]
vpsllq ymm25, ymm24, 2
vpaddq ymm1 {{k1}}, ymm1, ymm25
vpbroadcastq ymm26, qword ptr [rdi+9256]
vpsllq ymm27, ymm26, 2
vpaddq ymm1 {{k2}}, ymm1, ymm27
vpbroadcastq ymm28, qword ptr [rdi+9264]
vpsllq ymm29, ymm28, 2
vpaddq ymm1 {{k3}}, ymm1, ymm29
vpbroadcastq ymm30, qword ptr [rdi+9272]
vpsllq ymm31, ymm30, 2
vpaddq ymm1 {{k4}}, ymm1, ymm31
vmovdqu64 ymm9, ymmword ptr [rdi+8224]
vpxorq ymm2, ymm2, ymm2
vpbroadcastq ymm16, qword ptr [rdi+9280]
vpsllq ymm17, ymm16, 2
vpaddq ymm2 {{k1}}, ymm2, ymm17
vpbroadcastq ymm18, qword ptr [rdi+9288]
vpsllq ymm19, ymm18, 2
vpaddq ymm2 {{k2}}, ymm2, ymm19
vpbroadcastq ymm20, qword ptr [rdi+9296]
vpsllq ymm21, ymm20, 2
vpaddq ymm2 {{k3}}, ymm2, ymm21
vpbroadcastq ymm22, qword ptr [rdi+9304]
vpsllq ymm23, ymm22, 2
vpaddq ymm2 {{k4}}, ymm2, ymm23
vmovdqu64 ymm10, ymmword ptr [rdi+8256]
vpxorq ymm3, ymm3, ymm3
vpbroadcastq ymm24, qword ptr [rdi+9312]
vpsllq ymm25, ymm24, 2
vpaddq ymm3 {{k1}}, ymm3, ymm25
vpbroadcastq ymm26, qword ptr [rdi+9320]
vpsllq ymm27, ymm26, 2
vpaddq ymm3 {{k2}}, ymm3, ymm27
vpbroadcastq ymm28, qword ptr [rdi+9328]
vpsllq ymm29, ymm28, 2
vpaddq ymm3 {{k3}}, ymm3, ymm29
vpbroadcastq ymm30, qword ptr [rdi+9336]
vpsllq ymm31, ymm30, 2
vpaddq ymm3 {{k4}}, ymm3, ymm31
vmovdqu64 ymm11, ymmword ptr [rdi+8288]
vpxorq ymm4, ymm4, ymm4
vpbroadcastq ymm16, qword ptr [rdi+9344]
vpsllq ymm17, ymm16, 2
vpaddq ymm4 {{k1}}, ymm4, ymm17
vpbroadcastq ymm18, qword ptr [rdi+9352]
vpsllq ymm19, ymm18, 2
vpaddq ymm4 {{k2}}, ymm4, ymm19
vpbroadcastq ymm20, qword ptr [rdi+9360]
vpsllq ymm21, ymm20, 2
vpaddq ymm4 {{k3}}, ymm4, ymm21
vpbroadcastq ymm22, qword ptr [rdi+9368]
vpsllq ymm23, ymm22, 2
vpaddq ymm4 {{k4}}, ymm4, ymm23
vmovdqu64 ymm12, ymmword ptr [rdi+8320]
vpxorq ymm5, ymm5, ymm5
vpbroadcastq ymm24, qword ptr [rdi+9376]
vpsllq ymm25, ymm24, 2
vpaddq ymm5 {{k1}}, ymm5, ymm25
vpbroadcastq ymm26, qword ptr [rdi+9384]
vpsllq ymm27, ymm26, 2
vpaddq ymm5 {{k2}}, ymm5, ymm27
vpbroadcastq ymm28, qword ptr [rdi+9392]
vpsllq ymm29, ymm28, 2
vpaddq ymm5 {{k3}}, ymm5, ymm29
vpbroadcastq ymm30, qword ptr [rdi+9400]
vpsllq ymm31, ymm30, 2
vpaddq ymm5 {{k4}}, ymm5, ymm31
vmovdqu64 ymm13, ymmword ptr [rdi+8352]
vpxorq ymm6, ymm6, ymm6
vpbroadcastq ymm16, qword ptr [rdi+9408]
vpsllq ymm17, ymm16, 2
vpaddq ymm6 {{k1}}, ymm6, ymm17
vpbroadcastq ymm18, qword ptr [rdi+9416]
vpsllq ymm19, ymm18, 2
vpaddq ymm6 {{k2}}, ymm6, ymm19
vpbroadcastq ymm20, qword ptr [rdi+9424]
vpsllq ymm21, ymm20, 2
vpaddq ymm6 {{k3}}, ymm6, ymm21
vpbroadcastq ymm22, qword ptr [rdi+9432]
vpsllq ymm23, ymm22, 2
vpaddq ymm6 {{k4}}, ymm6, ymm23
vmovdqu64 ymm14, ymmword ptr [rdi+8384]
vpxorq ymm7, ymm7, ymm7
vpbroadcastq ymm24, qword ptr [rdi+9440]
vpsllq ymm25, ymm24, 2
vpaddq ymm7 {{k1}}, ymm7, ymm25
vpbroadcastq ymm26, qword ptr [rdi+9448]
vpsllq ymm27, ymm26, 2
vpaddq ymm7 {{k2}}, ymm7, ymm27
vpbroadcastq ymm28, qword ptr [rdi+9456]
vpsllq ymm29, ymm28, 2
vpaddq ymm7 {{k3}}, ymm7, ymm29
vpbroadcastq ymm30, qword ptr [rdi+9464]
vpsllq ymm31, ymm30, 2
vpaddq ymm7 {{k4}}, ymm7, ymm31
vmovdqu64 ymm15, ymmword ptr [rdi+8416]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9984], ymm0
vmovdqu64 ymmword ptr [rdi+10016], ymm1
vmovdqu64 ymmword ptr [rdi+10048], ymm2
vmovdqu64 ymmword ptr [rdi+10080], ymm3
vmovdqu64 ymmword ptr [rdi+10112], ymm4
vmovdqu64 ymmword ptr [rdi+10144], ymm5
vmovdqu64 ymmword ptr [rdi+10176], ymm6
vmovdqu64 ymmword ptr [rdi+10208], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8192]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9216]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9472]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+9224]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+9480]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+9232]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+9488]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+9240]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+9496]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+8224]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9248]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9504]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9256]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9512]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9264]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9520]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9272]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9528]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+8256]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9280]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9536]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9288]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9544]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9296]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9552]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9304]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9560]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+8288]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9312]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9568]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9320]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9576]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9328]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9584]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9336]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9592]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+8320]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9344]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9600]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9352]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9608]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9360]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9616]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9368]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9624]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+8352]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9376]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9632]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9384]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9640]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9392]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9648]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9400]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9656]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+8384]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9408]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9664]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9416]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9672]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9424]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9680]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9432]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9688]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+8416]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9440]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9696]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9448]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9704]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9456]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9712]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9464]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9720]{{1to4}}
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+10240], ymm0
vmovdqu64 ymmword ptr [rdi+10272], ymm1
vmovdqu64 ymmword ptr [rdi+10304], ymm2
vmovdqu64 ymmword ptr [rdi+10336], ymm3
vmovdqu64 ymmword ptr [rdi+10368], ymm4
vmovdqu64 ymmword ptr [rdi+10400], ymm5
vmovdqu64 ymmword ptr [rdi+10432], ymm6
vmovdqu64 ymmword ptr [rdi+10464], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+9472]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+9504]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+9536]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+9568]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+9600]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+9632]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+9664]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+9696]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+10496], ymm0
vmovdqu64 ymmword ptr [rdi+10528], ymm1
vmovdqu64 ymmword ptr [rdi+10560], ymm2
vmovdqu64 ymmword ptr [rdi+10592], ymm3
vmovdqu64 ymmword ptr [rdi+10624], ymm4
vmovdqu64 ymmword ptr [rdi+10656], ymm5
vmovdqu64 ymmword ptr [rdi+10688], ymm6
vmovdqu64 ymmword ptr [rdi+10720], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+8192]
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+9216]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+9224]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+9232]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+9240]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+4256]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+8224]
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+9248]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+9256]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+9264]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+9272]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+4288]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+8256]
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+9280]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+9288]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+9296]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+9304]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+4320]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+8288]
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+9312]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+9320]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+9328]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+9336]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+4352]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+8320]
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+9344]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+9352]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+9360]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+9368]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+4384]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+8352]
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+9376]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+9384]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+9392]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+9400]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+4416]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+8384]
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+9408]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+9416]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+9424]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+9432]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+4448]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+8416]
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+9440]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+9448]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+9456]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+9464]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+4480]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+10752], ymm0
vmovdqu64 ymmword ptr [rdi+10784], ymm1
vmovdqu64 ymmword ptr [rdi+10816], ymm2
vmovdqu64 ymmword ptr [rdi+10848], ymm3
vmovdqu64 ymmword ptr [rdi+10880], ymm4
vmovdqu64 ymmword ptr [rdi+10912], ymm5
vmovdqu64 ymmword ptr [rdi+10944], ymm6
vmovdqu64 ymmword ptr [rdi+10976], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+6912]
vmovdqu64 ymm8, ymmword ptr [rdi+4864]
vmovdqu64 ymm1, ymmword ptr [rdi+6944]
vmovdqu64 ymm9, ymmword ptr [rdi+4896]
vmovdqu64 ymm2, ymmword ptr [rdi+6976]
vmovdqu64 ymm10, ymmword ptr [rdi+4928]
vmovdqu64 ymm3, ymmword ptr [rdi+7008]
vmovdqu64 ymm11, ymmword ptr [rdi+4960]
vmovdqu64 ymm4, ymmword ptr [rdi+7040]
vmovdqu64 ymm12, ymmword ptr [rdi+4992]
vmovdqu64 ymm5, ymmword ptr [rdi+7072]
vmovdqu64 ymm13, ymmword ptr [rdi+5024]
vmovdqu64 ymm6, ymmword ptr [rdi+7104]
vmovdqu64 ymm14, ymmword ptr [rdi+5056]
vmovdqu64 ymm7, ymmword ptr [rdi+7136]
vmovdqu64 ymm15, ymmword ptr [rdi+5088]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11008], ymm0
vmovdqu64 ymmword ptr [rdi+11040], ymm1
vmovdqu64 ymmword ptr [rdi+11072], ymm2
vmovdqu64 ymmword ptr [rdi+11104], ymm3
vmovdqu64 ymmword ptr [rdi+11136], ymm4
vmovdqu64 ymmword ptr [rdi+11168], ymm5
vmovdqu64 ymmword ptr [rdi+11200], ymm6
vmovdqu64 ymmword ptr [rdi+11232], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11008]
vmovdqu64 ymm1, ymmword ptr [rdi+11040]
vmovdqu64 ymm2, ymmword ptr [rdi+11072]
vmovdqu64 ymm3, ymmword ptr [rdi+11104]
vmovdqu64 ymm4, ymmword ptr [rdi+11136]
vmovdqu64 ymm5, ymmword ptr [rdi+11168]
vmovdqu64 ymm6, ymmword ptr [rdi+11200]
vmovdqu64 ymm7, ymmword ptr [rdi+11232]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+11264], ymm0
vmovdqu64 ymmword ptr [rdi+11296], ymm1
vmovdqu64 ymmword ptr [rdi+11328], ymm2
vmovdqu64 ymmword ptr [rdi+11360], ymm3
vmovdqu64 ymmword ptr [rdi+11392], ymm4
vmovdqu64 ymmword ptr [rdi+11424], ymm5
vmovdqu64 ymmword ptr [rdi+11456], ymm6
vmovdqu64 ymmword ptr [rdi+11488], ymm7
vpxorq ymm0, ymm0, ymm0
vpbroadcastq ymm16, qword ptr [rdi+11008]
vpsllq ymm17, ymm16, 1
vpsllq ymm18, ymm16, 2
vpaddq ymm17, ymm17, ymm18
vpaddq ymm0 {{k1}}, ymm0, ymm17
vpbroadcastq ymm19, qword ptr [rdi+11016]
vpsllq ymm20, ymm19, 1
vpsllq ymm21, ymm19, 2
vpaddq ymm20, ymm20, ymm21
vpaddq ymm0 {{k2}}, ymm0, ymm20
vpbroadcastq ymm22, qword ptr [rdi+11024]
vpsllq ymm23, ymm22, 1
vpsllq ymm24, ymm22, 2
vpaddq ymm23, ymm23, ymm24
vpaddq ymm0 {{k3}}, ymm0, ymm23
vpbroadcastq ymm25, qword ptr [rdi+11032]
vpsllq ymm26, ymm25, 1
vpsllq ymm27, ymm25, 2
vpaddq ymm26, ymm26, ymm27
vpaddq ymm0 {{k4}}, ymm0, ymm26
vmovdqu64 ymm8, ymmword ptr [rdi+11264]
vpxorq ymm1, ymm1, ymm1
vpbroadcastq ymm28, qword ptr [rdi+11040]
vpsllq ymm29, ymm28, 1
vpsllq ymm30, ymm28, 2
vpaddq ymm29, ymm29, ymm30
vpaddq ymm1 {{k1}}, ymm1, ymm29
vpbroadcastq ymm31, qword ptr [rdi+11048]
vpsllq ymm16, ymm31, 1
vpsllq ymm17, ymm31, 2
vpaddq ymm16, ymm16, ymm17
vpaddq ymm1 {{k2}}, ymm1, ymm16
vpbroadcastq ymm18, qword ptr [rdi+11056]
vpsllq ymm19, ymm18, 1
vpsllq ymm20, ymm18, 2
vpaddq ymm19, ymm19, ymm20
vpaddq ymm1 {{k3}}, ymm1, ymm19
vpbroadcastq ymm21, qword ptr [rdi+11064]
vpsllq ymm22, ymm21, 1
vpsllq ymm23, ymm21, 2
vpaddq ymm22, ymm22, ymm23
vpaddq ymm1 {{k4}}, ymm1, ymm22
vmovdqu64 ymm9, ymmword ptr [rdi+11296]
vpxorq ymm2, ymm2, ymm2
vpbroadcastq ymm24, qword ptr [rdi+11072]
vpsllq ymm25, ymm24, 1
vpsllq ymm26, ymm24, 2
vpaddq ymm25, ymm25, ymm26
vpaddq ymm2 {{k1}}, ymm2, ymm25
vpbroadcastq ymm27, qword ptr [rdi+11080]
vpsllq ymm28, ymm27, 1
vpsllq ymm29, ymm27, 2
vpaddq ymm28, ymm28, ymm29
vpaddq ymm2 {{k2}}, ymm2, ymm28
vpbroadcastq ymm30, qword ptr [rdi+11088]
vpsllq ymm31, ymm30, 1
vpsllq ymm16, ymm30, 2
vpaddq ymm31, ymm31, ymm16
vpaddq ymm2 {{k3}}, ymm2, ymm31
vpbroadcastq ymm17, qword ptr [rdi+11096]
vpsllq ymm18, ymm17, 1
vpsllq ymm19, ymm17, 2
vpaddq ymm18, ymm18, ymm19
vpaddq ymm2 {{k4}}, ymm2, ymm18
vmovdqu64 ymm10, ymmword ptr [rdi+11328]
vpxorq ymm3, ymm3, ymm3
vpbroadcastq ymm20, qword ptr [rdi+11104]
vpsllq ymm21, ymm20, 1
vpsllq ymm22, ymm20, 2
vpaddq ymm21, ymm21, ymm22
vpaddq ymm3 {{k1}}, ymm3, ymm21
vpbroadcastq ymm23, qword ptr [rdi+11112]
vpsllq ymm24, ymm23, 1
vpsllq ymm25, ymm23, 2
vpaddq ymm24, ymm24, ymm25
vpaddq ymm3 {{k2}}, ymm3, ymm24
vpbroadcastq ymm26, qword ptr [rdi+11120]
vpsllq ymm27, ymm26, 1
vpsllq ymm28, ymm26, 2
vpaddq ymm27, ymm27, ymm28
vpaddq ymm3 {{k3}}, ymm3, ymm27
vpbroadcastq ymm29, qword ptr [rdi+11128]
vpsllq ymm30, ymm29, 1
vpsllq ymm31, ymm29, 2
vpaddq ymm30, ymm30, ymm31
vpaddq ymm3 {{k4}}, ymm3, ymm30
vmovdqu64 ymm11, ymmword ptr [rdi+11360]
vpxorq ymm4, ymm4, ymm4
vpbroadcastq ymm16, qword ptr [rdi+11136]
vpsllq ymm17, ymm16, 1
vpsllq ymm18, ymm16, 2
vpaddq ymm17, ymm17, ymm18
vpaddq ymm4 {{k1}}, ymm4, ymm17
vpbroadcastq ymm19, qword ptr [rdi+11144]
vpsllq ymm20, ymm19, 1
vpsllq ymm21, ymm19, 2
vpaddq ymm20, ymm20, ymm21
vpaddq ymm4 {{k2}}, ymm4, ymm20
vpbroadcastq ymm22, qword ptr [rdi+11152]
vpsllq ymm23, ymm22, 1
vpsllq ymm24, ymm22, 2
vpaddq ymm23, ymm23, ymm24
vpaddq ymm4 {{k3}}, ymm4, ymm23
vpbroadcastq ymm25, qword ptr [rdi+11160]
vpsllq ymm26, ymm25, 1
vpsllq ymm27, ymm25, 2
vpaddq ymm26, ymm26, ymm27
vpaddq ymm4 {{k4}}, ymm4, ymm26
vmovdqu64 ymm12, ymmword ptr [rdi+11392]
vpxorq ymm5, ymm5, ymm5
vpbroadcastq ymm28, qword ptr [rdi+11168]
vpsllq ymm29, ymm28, 1
vpsllq ymm30, ymm28, 2
vpaddq ymm29, ymm29, ymm30
vpaddq ymm5 {{k1}}, ymm5, ymm29
vpbroadcastq ymm31, qword ptr [rdi+11176]
vpsllq ymm16, ymm31, 1
vpsllq ymm17, ymm31, 2
vpaddq ymm16, ymm16, ymm17
vpaddq ymm5 {{k2}}, ymm5, ymm16
vpbroadcastq ymm18, qword ptr [rdi+11184]
vpsllq ymm19, ymm18, 1
vpsllq ymm20, ymm18, 2
vpaddq ymm19, ymm19, ymm20
vpaddq ymm5 {{k3}}, ymm5, ymm19
vpbroadcastq ymm21, qword ptr [rdi+11192]
vpsllq ymm22, ymm21, 1
vpsllq ymm23, ymm21, 2
vpaddq ymm22, ymm22, ymm23
vpaddq ymm5 {{k4}}, ymm5, ymm22
vmovdqu64 ymm13, ymmword ptr [rdi+11424]
vpxorq ymm6, ymm6, ymm6
vpbroadcastq ymm24, qword ptr [rdi+11200]
vpsllq ymm25, ymm24, 1
vpsllq ymm26, ymm24, 2
vpaddq ymm25, ymm25, ymm26
vpaddq ymm6 {{k1}}, ymm6, ymm25
vpbroadcastq ymm27, qword ptr [rdi+11208]
vpsllq ymm28, ymm27, 1
vpsllq ymm29, ymm27, 2
vpaddq ymm28, ymm28, ymm29
vpaddq ymm6 {{k2}}, ymm6, ymm28
vpbroadcastq ymm30, qword ptr [rdi+11216]
vpsllq ymm31, ymm30, 1
vpsllq ymm16, ymm30, 2
vpaddq ymm31, ymm31, ymm16
vpaddq ymm6 {{k3}}, ymm6, ymm31
vpbroadcastq ymm17, qword ptr [rdi+11224]
vpsllq ymm18, ymm17, 1
vpsllq ymm19, ymm17, 2
vpaddq ymm18, ymm18, ymm19
vpaddq ymm6 {{k4}}, ymm6, ymm18
vmovdqu64 ymm14, ymmword ptr [rdi+11456]
vpxorq ymm7, ymm7, ymm7
vpbroadcastq ymm20, qword ptr [rdi+11232]
vpsllq ymm21, ymm20, 1
vpsllq ymm22, ymm20, 2
vpaddq ymm21, ymm21, ymm22
vpaddq ymm7 {{k1}}, ymm7, ymm21
vpbroadcastq ymm23, qword ptr [rdi+11240]
vpsllq ymm24, ymm23, 1
vpsllq ymm25, ymm23, 2
vpaddq ymm24, ymm24, ymm25
vpaddq ymm7 {{k2}}, ymm7, ymm24
vpbroadcastq ymm26, qword ptr [rdi+11248]
vpsllq ymm27, ymm26, 1
vpsllq ymm28, ymm26, 2
vpaddq ymm27, ymm27, ymm28
vpaddq ymm7 {{k3}}, ymm7, ymm27
vpbroadcastq ymm29, qword ptr [rdi+11256]
vpsllq ymm30, ymm29, 1
vpsllq ymm31, ymm29, 2
vpaddq ymm30, ymm30, ymm31
vpaddq ymm7 {{k4}}, ymm7, ymm30
vmovdqu64 ymm15, ymmword ptr [rdi+11488]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11008], ymm0
vmovdqu64 ymmword ptr [rdi+11040], ymm1
vmovdqu64 ymmword ptr [rdi+11072], ymm2
vmovdqu64 ymmword ptr [rdi+11104], ymm3
vmovdqu64 ymmword ptr [rdi+11136], ymm4
vmovdqu64 ymmword ptr [rdi+11168], ymm5
vmovdqu64 ymmword ptr [rdi+11200], ymm6
vmovdqu64 ymmword ptr [rdi+11232], ymm7
vpxorq ymm0, ymm0, ymm0
vpbroadcastq ymm16, qword ptr [rdi+6656]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k1}}, ymm0, ymm17
vpbroadcastq ymm18, qword ptr [rdi+6664]
vpsllq ymm19, ymm18, 2
vpaddq ymm0 {{k2}}, ymm0, ymm19
vpbroadcastq ymm20, qword ptr [rdi+6672]
vpsllq ymm21, ymm20, 2
vpaddq ymm0 {{k3}}, ymm0, ymm21
vpbroadcastq ymm22, qword ptr [rdi+6680]
vpsllq ymm23, ymm22, 2
vpaddq ymm0 {{k4}}, ymm0, ymm23
vmovdqu64 ymm8, ymmword ptr [rdi+11008]
vpxorq ymm1, ymm1, ymm1
vpbroadcastq ymm24, qword ptr [rdi+6688]
vpsllq ymm25, ymm24, 2
vpaddq ymm1 {{k1}}, ymm1, ymm25
vpbroadcastq ymm26, qword ptr [rdi+6696]
vpsllq ymm27, ymm26, 2
vpaddq ymm1 {{k2}}, ymm1, ymm27
vpbroadcastq ymm28, qword ptr [rdi+6704]
vpsllq ymm29, ymm28, 2
vpaddq ymm1 {{k3}}, ymm1, ymm29
vpbroadcastq ymm30, qword ptr [rdi+6712]
vpsllq ymm31, ymm30, 2
vpaddq ymm1 {{k4}}, ymm1, ymm31
vmovdqu64 ymm9, ymmword ptr [rdi+11040]
vpxorq ymm2, ymm2, ymm2
vpbroadcastq ymm16, qword ptr [rdi+6720]
vpsllq ymm17, ymm16, 2
vpaddq ymm2 {{k1}}, ymm2, ymm17
vpbroadcastq ymm18, qword ptr [rdi+6728]
vpsllq ymm19, ymm18, 2
vpaddq ymm2 {{k2}}, ymm2, ymm19
vpbroadcastq ymm20, qword ptr [rdi+6736]
vpsllq ymm21, ymm20, 2
vpaddq ymm2 {{k3}}, ymm2, ymm21
vpbroadcastq ymm22, qword ptr [rdi+6744]
vpsllq ymm23, ymm22, 2
vpaddq ymm2 {{k4}}, ymm2, ymm23
vmovdqu64 ymm10, ymmword ptr [rdi+11072]
vpxorq ymm3, ymm3, ymm3
vpbroadcastq ymm24, qword ptr [rdi+6752]
vpsllq ymm25, ymm24, 2
vpaddq ymm3 {{k1}}, ymm3, ymm25
vpbroadcastq ymm26, qword ptr [rdi+6760]
vpsllq ymm27, ymm26, 2
vpaddq ymm3 {{k2}}, ymm3, ymm27
vpbroadcastq ymm28, qword ptr [rdi+6768]
vpsllq ymm29, ymm28, 2
vpaddq ymm3 {{k3}}, ymm3, ymm29
vpbroadcastq ymm30, qword ptr [rdi+6776]
vpsllq ymm31, ymm30, 2
vpaddq ymm3 {{k4}}, ymm3, ymm31
vmovdqu64 ymm11, ymmword ptr [rdi+11104]
vpxorq ymm4, ymm4, ymm4
vpbroadcastq ymm16, qword ptr [rdi+6784]
vpsllq ymm17, ymm16, 2
vpaddq ymm4 {{k1}}, ymm4, ymm17
vpbroadcastq ymm18, qword ptr [rdi+6792]
vpsllq ymm19, ymm18, 2
vpaddq ymm4 {{k2}}, ymm4, ymm19
vpbroadcastq ymm20, qword ptr [rdi+6800]
vpsllq ymm21, ymm20, 2
vpaddq ymm4 {{k3}}, ymm4, ymm21
vpbroadcastq ymm22, qword ptr [rdi+6808]
vpsllq ymm23, ymm22, 2
vpaddq ymm4 {{k4}}, ymm4, ymm23
vmovdqu64 ymm12, ymmword ptr [rdi+11136]
vpxorq ymm5, ymm5, ymm5
vpbroadcastq ymm24, qword ptr [rdi+6816]
vpsllq ymm25, ymm24, 2
vpaddq ymm5 {{k1}}, ymm5, ymm25
vpbroadcastq ymm26, qword ptr [rdi+6824]
vpsllq ymm27, ymm26, 2
vpaddq ymm5 {{k2}}, ymm5, ymm27
vpbroadcastq ymm28, qword ptr [rdi+6832]
vpsllq ymm29, ymm28, 2
vpaddq ymm5 {{k3}}, ymm5, ymm29
vpbroadcastq ymm30, qword ptr [rdi+6840]
vpsllq ymm31, ymm30, 2
vpaddq ymm5 {{k4}}, ymm5, ymm31
vmovdqu64 ymm13, ymmword ptr [rdi+11168]
vpxorq ymm6, ymm6, ymm6
vpbroadcastq ymm16, qword ptr [rdi+6848]
vpsllq ymm17, ymm16, 2
vpaddq ymm6 {{k1}}, ymm6, ymm17
vpbroadcastq ymm18, qword ptr [rdi+6856]
vpsllq ymm19, ymm18, 2
vpaddq ymm6 {{k2}}, ymm6, ymm19
vpbroadcastq ymm20, qword ptr [rdi+6864]
vpsllq ymm21, ymm20, 2
vpaddq ymm6 {{k3}}, ymm6, ymm21
vpbroadcastq ymm22, qword ptr [rdi+6872]
vpsllq ymm23, ymm22, 2
vpaddq ymm6 {{k4}}, ymm6, ymm23
vmovdqu64 ymm14, ymmword ptr [rdi+11200]
vpxorq ymm7, ymm7, ymm7
vpbroadcastq ymm24, qword ptr [rdi+6880]
vpsllq ymm25, ymm24, 2
vpaddq ymm7 {{k1}}, ymm7, ymm25
vpbroadcastq ymm26, qword ptr [rdi+6888]
vpsllq ymm27, ymm26, 2
vpaddq ymm7 {{k2}}, ymm7, ymm27
vpbroadcastq ymm28, qword ptr [rdi+6896]
vpsllq ymm29, ymm28, 2
vpaddq ymm7 {{k3}}, ymm7, ymm29
vpbroadcastq ymm30, qword ptr [rdi+6904]
vpsllq ymm31, ymm30, 2
vpaddq ymm7 {{k4}}, ymm7, ymm31
vmovdqu64 ymm15, ymmword ptr [rdi+11232]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11008], ymm0
vmovdqu64 ymmword ptr [rdi+11040], ymm1
vmovdqu64 ymmword ptr [rdi+11072], ymm2
vmovdqu64 ymmword ptr [rdi+11104], ymm3
vmovdqu64 ymmword ptr [rdi+11136], ymm4
vmovdqu64 ymmword ptr [rdi+11168], ymm5
vmovdqu64 ymmword ptr [rdi+11200], ymm6
vmovdqu64 ymmword ptr [rdi+11232], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8192]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9216]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9472]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+9224]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+9480]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+9232]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+9488]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+9240]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+9496]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+10496]
vmovdqu64 ymm1, ymmword ptr [rdi+8224]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9248]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9504]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9256]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9512]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9264]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9520]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9272]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9528]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+10528]
vmovdqu64 ymm2, ymmword ptr [rdi+8256]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9280]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9536]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9288]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9544]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9296]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9552]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9304]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9560]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+10560]
vmovdqu64 ymm3, ymmword ptr [rdi+8288]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9312]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9568]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9320]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9576]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9328]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9584]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9336]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9592]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+10592]
vmovdqu64 ymm4, ymmword ptr [rdi+8320]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9344]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9600]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9352]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9608]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9360]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9616]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9368]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9624]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+10624]
vmovdqu64 ymm5, ymmword ptr [rdi+8352]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9376]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9632]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9384]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9640]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9392]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9648]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9400]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9656]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+10656]
vmovdqu64 ymm6, ymmword ptr [rdi+8384]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9408]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9664]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9416]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9672]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9424]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9680]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9432]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9688]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+10688]
vmovdqu64 ymm7, ymmword ptr [rdi+8416]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9440]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9696]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9448]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9704]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9456]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9712]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9464]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9720]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+10720]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8192], ymm0
vmovdqu64 ymmword ptr [rdi+8224], ymm1
vmovdqu64 ymmword ptr [rdi+8256], ymm2
vmovdqu64 ymmword ptr [rdi+8288], ymm3
vmovdqu64 ymmword ptr [rdi+8320], ymm4
vmovdqu64 ymmword ptr [rdi+8352], ymm5
vmovdqu64 ymmword ptr [rdi+8384], ymm6
vmovdqu64 ymmword ptr [rdi+8416], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+9728]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10240]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+10248]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+10256]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+10264]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4256]
vmovdqu64 ymm1, ymmword ptr [rdi+9760]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10272]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+10280]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+10288]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+10296]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4288]
vmovdqu64 ymm2, ymmword ptr [rdi+9792]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10304]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+10312]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+10320]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+10328]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4320]
vmovdqu64 ymm3, ymmword ptr [rdi+9824]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10336]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+10344]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+10352]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+10360]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4352]
vmovdqu64 ymm4, ymmword ptr [rdi+9856]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10368]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+10376]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+10384]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+10392]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4384]
vmovdqu64 ymm5, ymmword ptr [rdi+9888]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10400]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+10408]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+10416]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+10424]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4416]
vmovdqu64 ymm6, ymmword ptr [rdi+9920]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10432]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+10440]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+10448]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+10456]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4448]
vmovdqu64 ymm7, ymmword ptr [rdi+9952]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10464]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+10472]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+10480]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+10488]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4480]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+9216], ymm0
vmovdqu64 ymmword ptr [rdi+9248], ymm1
vmovdqu64 ymmword ptr [rdi+9280], ymm2
vmovdqu64 ymmword ptr [rdi+9312], ymm3
vmovdqu64 ymmword ptr [rdi+9344], ymm4
vmovdqu64 ymmword ptr [rdi+9376], ymm5
vmovdqu64 ymmword ptr [rdi+9408], ymm6
vmovdqu64 ymmword ptr [rdi+9440], ymm7
vmovdqu64 ymm0 {{k1}} {{z}}, ymmword ptr [rdi+8960]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10240]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vmovdqu64 ymm1 {{k1}} {{z}}, ymmword ptr [rdi+8992]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10272]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vmovdqu64 ymm2 {{k1}} {{z}}, ymmword ptr [rdi+9024]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10304]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vmovdqu64 ymm3 {{k1}} {{z}}, ymmword ptr [rdi+9056]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10336]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vmovdqu64 ymm4 {{k1}} {{z}}, ymmword ptr [rdi+9088]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10368]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vmovdqu64 ymm5 {{k1}} {{z}}, ymmword ptr [rdi+9120]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10400]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vmovdqu64 ymm6 {{k1}} {{z}}, ymmword ptr [rdi+9152]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10432]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vmovdqu64 ymm7 {{k1}} {{z}}, ymmword ptr [rdi+9184]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10464]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+9472], ymm0
vmovdqu64 ymmword ptr [rdi+9504], ymm1
vmovdqu64 ymmword ptr [rdi+9536], ymm2
vmovdqu64 ymmword ptr [rdi+9568], ymm3
vmovdqu64 ymmword ptr [rdi+9600], ymm4
vmovdqu64 ymmword ptr [rdi+9632], ymm5
vmovdqu64 ymmword ptr [rdi+9664], ymm6
vmovdqu64 ymmword ptr [rdi+9696], ymm7
vmovdqu64 ymm0 {{k1}} {{z}}, ymmword ptr [rdi+8704]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8960]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10240]{{1to4}}
vmovdqu64 ymm1 {{k1}} {{z}}, ymmword ptr [rdi+8736]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8992]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10272]{{1to4}}
vmovdqu64 ymm2 {{k1}} {{z}}, ymmword ptr [rdi+8768]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9024]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10304]{{1to4}}
vmovdqu64 ymm3 {{k1}} {{z}}, ymmword ptr [rdi+8800]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9056]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10336]{{1to4}}
vmovdqu64 ymm4 {{k1}} {{z}}, ymmword ptr [rdi+8832]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9088]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10368]{{1to4}}
vmovdqu64 ymm5 {{k1}} {{z}}, ymmword ptr [rdi+8864]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9120]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10400]{{1to4}}
vmovdqu64 ymm6 {{k1}} {{z}}, ymmword ptr [rdi+8896]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9152]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10432]{{1to4}}
vmovdqu64 ymm7 {{k1}} {{z}}, ymmword ptr [rdi+8928]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9184]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10464]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11264], ymm0
vmovdqu64 ymmword ptr [rdi+11296], ymm1
vmovdqu64 ymmword ptr [rdi+11328], ymm2
vmovdqu64 ymmword ptr [rdi+11360], ymm3
vmovdqu64 ymmword ptr [rdi+11392], ymm4
vmovdqu64 ymmword ptr [rdi+11424], ymm5
vmovdqu64 ymmword ptr [rdi+11456], ymm6
vmovdqu64 ymmword ptr [rdi+11488], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8968]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10248]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9000]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10280]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9032]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10312]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9064]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10344]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9096]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10376]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9128]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10408]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9160]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10440]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9192]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10472]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8936]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11520], ymm0
vmovdqu64 ymmword ptr [rdi+11552], ymm1
vmovdqu64 ymmword ptr [rdi+11584], ymm2
vmovdqu64 ymmword ptr [rdi+11616], ymm3
vmovdqu64 ymmword ptr [rdi+11648], ymm4
vmovdqu64 ymmword ptr [rdi+11680], ymm5
vmovdqu64 ymmword ptr [rdi+11712], ymm6
vmovdqu64 ymmword ptr [rdi+11744], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8712]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8968]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10248]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+8744]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9000]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10280]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+8776]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9032]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10312]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+8808]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9064]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10344]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+8840]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9096]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10376]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+8872]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9128]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10408]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+8904]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9160]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10440]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+8936]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9192]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10472]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11776], ymm0
vmovdqu64 ymmword ptr [rdi+11808], ymm1
vmovdqu64 ymmword ptr [rdi+11840], ymm2
vmovdqu64 ymmword ptr [rdi+11872], ymm3
vmovdqu64 ymmword ptr [rdi+11904], ymm4
vmovdqu64 ymmword ptr [rdi+11936], ymm5
vmovdqu64 ymmword ptr [rdi+11968], ymm6
vmovdqu64 ymmword ptr [rdi+12000], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8976]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10256]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9008]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10288]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9040]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10320]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9072]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10352]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9104]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10384]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9136]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10416]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9168]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10448]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9200]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10480]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8944]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12032], ymm0
vmovdqu64 ymmword ptr [rdi+12064], ymm1
vmovdqu64 ymmword ptr [rdi+12096], ymm2
vmovdqu64 ymmword ptr [rdi+12128], ymm3
vmovdqu64 ymmword ptr [rdi+12160], ymm4
vmovdqu64 ymmword ptr [rdi+12192], ymm5
vmovdqu64 ymmword ptr [rdi+12224], ymm6
vmovdqu64 ymmword ptr [rdi+12256], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8720]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8976]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10256]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+8752]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9008]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10288]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+8784]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9040]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10320]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+8816]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9072]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10352]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+8848]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9104]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10384]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+8880]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9136]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10416]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+8912]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9168]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10448]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+8944]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9200]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10480]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12288], ymm0
vmovdqu64 ymmword ptr [rdi+12320], ymm1
vmovdqu64 ymmword ptr [rdi+12352], ymm2
vmovdqu64 ymmword ptr [rdi+12384], ymm3
vmovdqu64 ymmword ptr [rdi+12416], ymm4
vmovdqu64 ymmword ptr [rdi+12448], ymm5
vmovdqu64 ymmword ptr [rdi+12480], ymm6
vmovdqu64 ymmword ptr [rdi+12512], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8984]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10264]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9016]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10296]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9048]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10328]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9080]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10360]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9112]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10392]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9144]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10424]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9176]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10456]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9208]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10488]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8952]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12544], ymm0
vmovdqu64 ymmword ptr [rdi+12576], ymm1
vmovdqu64 ymmword ptr [rdi+12608], ymm2
vmovdqu64 ymmword ptr [rdi+12640], ymm3
vmovdqu64 ymmword ptr [rdi+12672], ymm4
vmovdqu64 ymmword ptr [rdi+12704], ymm5
vmovdqu64 ymmword ptr [rdi+12736], ymm6
vmovdqu64 ymmword ptr [rdi+12768], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8728]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8984]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10264]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+8760]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9016]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10296]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+8792]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9048]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10328]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+8824]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9080]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10360]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+8856]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9112]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10392]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+8888]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9144]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10424]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+8920]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9176]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10456]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+8952]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9208]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10488]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12800], ymm0
vmovdqu64 ymmword ptr [rdi+12832], ymm1
vmovdqu64 ymmword ptr [rdi+12864], ymm2
vmovdqu64 ymmword ptr [rdi+12896], ymm3
vmovdqu64 ymmword ptr [rdi+12928], ymm4
vmovdqu64 ymmword ptr [rdi+12960], ymm5
vmovdqu64 ymmword ptr [rdi+12992], ymm6
vmovdqu64 ymmword ptr [rdi+13024], ymm7
vpbroadcastq ymm0 {{k2}} {{z}}, qword ptr [rdi+11520]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9472]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+12032]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+12544]{{1to4}}
vpbroadcastq ymm8 {{k2}} {{z}}, qword ptr [rdi+11776]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+11264]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+12288]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+12800]{{1to4}}
vpbroadcastq ymm1 {{k2}} {{z}}, qword ptr [rdi+11552]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9504]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+12064]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+12576]{{1to4}}
vpbroadcastq ymm9 {{k2}} {{z}}, qword ptr [rdi+11808]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+11296]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+12320]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+12832]{{1to4}}
vpbroadcastq ymm2 {{k2}} {{z}}, qword ptr [rdi+11584]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9536]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+12096]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+12608]{{1to4}}
vpbroadcastq ymm10 {{k2}} {{z}}, qword ptr [rdi+11840]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+11328]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+12352]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+12864]{{1to4}}
vpbroadcastq ymm3 {{k2}} {{z}}, qword ptr [rdi+11616]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9568]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+12128]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+12640]{{1to4}}
vpbroadcastq ymm11 {{k2}} {{z}}, qword ptr [rdi+11872]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+11360]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+12384]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+12896]{{1to4}}
vpbroadcastq ymm4 {{k2}} {{z}}, qword ptr [rdi+11648]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9600]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+12160]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+12672]{{1to4}}
vpbroadcastq ymm12 {{k2}} {{z}}, qword ptr [rdi+11904]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+11392]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+12416]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+12928]{{1to4}}
vpbroadcastq ymm5 {{k2}} {{z}}, qword ptr [rdi+11680]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9632]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+12192]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+12704]{{1to4}}
vpbroadcastq ymm13 {{k2}} {{z}}, qword ptr [rdi+11936]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+11424]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+12448]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+12960]{{1to4}}
vpbroadcastq ymm6 {{k2}} {{z}}, qword ptr [rdi+11712]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9664]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+12224]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+12736]{{1to4}}
vpbroadcastq ymm14 {{k2}} {{z}}, qword ptr [rdi+11968]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+11456]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+12480]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+12992]{{1to4}}
vpbroadcastq ymm7 {{k2}} {{z}}, qword ptr [rdi+11744]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9696]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+12256]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+12768]{{1to4}}
vpbroadcastq ymm15 {{k2}} {{z}}, qword ptr [rdi+12000]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+11488]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+12512]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13024]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9472], ymm0
vmovdqu64 ymmword ptr [rdi+9504], ymm1
vmovdqu64 ymmword ptr [rdi+9536], ymm2
vmovdqu64 ymmword ptr [rdi+9568], ymm3
vmovdqu64 ymmword ptr [rdi+9600], ymm4
vmovdqu64 ymmword ptr [rdi+9632], ymm5
vmovdqu64 ymmword ptr [rdi+9664], ymm6
vmovdqu64 ymmword ptr [rdi+9696], ymm7
vmovdqu64 ymm0 {{k1}} {{z}}, ymmword ptr [rdi+8960]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10240]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vmovdqu64 ymm1 {{k1}} {{z}}, ymmword ptr [rdi+8992]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10272]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vmovdqu64 ymm2 {{k1}} {{z}}, ymmword ptr [rdi+9024]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10304]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vmovdqu64 ymm3 {{k1}} {{z}}, ymmword ptr [rdi+9056]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10336]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vmovdqu64 ymm4 {{k1}} {{z}}, ymmword ptr [rdi+9088]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10368]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vmovdqu64 ymm5 {{k1}} {{z}}, ymmword ptr [rdi+9120]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10400]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vmovdqu64 ymm6 {{k1}} {{z}}, ymmword ptr [rdi+9152]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10432]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vmovdqu64 ymm7 {{k1}} {{z}}, ymmword ptr [rdi+9184]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10464]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11264], ymm0
vmovdqu64 ymmword ptr [rdi+11296], ymm1
vmovdqu64 ymmword ptr [rdi+11328], ymm2
vmovdqu64 ymmword ptr [rdi+11360], ymm3
vmovdqu64 ymmword ptr [rdi+11392], ymm4
vmovdqu64 ymmword ptr [rdi+11424], ymm5
vmovdqu64 ymmword ptr [rdi+11456], ymm6
vmovdqu64 ymmword ptr [rdi+11488], ymm7
vmovdqu64 ymm0 {{k1}} {{z}}, ymmword ptr [rdi+8960]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10240]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vmovdqu64 ymm1 {{k1}} {{z}}, ymmword ptr [rdi+8992]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10272]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vmovdqu64 ymm2 {{k1}} {{z}}, ymmword ptr [rdi+9024]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10304]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vmovdqu64 ymm3 {{k1}} {{z}}, ymmword ptr [rdi+9056]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10336]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vmovdqu64 ymm4 {{k1}} {{z}}, ymmword ptr [rdi+9088]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10368]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vmovdqu64 ymm5 {{k1}} {{z}}, ymmword ptr [rdi+9120]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10400]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vmovdqu64 ymm6 {{k1}} {{z}}, ymmword ptr [rdi+9152]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10432]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vmovdqu64 ymm7 {{k1}} {{z}}, ymmword ptr [rdi+9184]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10464]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11520], ymm0
vmovdqu64 ymmword ptr [rdi+11552], ymm1
vmovdqu64 ymmword ptr [rdi+11584], ymm2
vmovdqu64 ymmword ptr [rdi+11616], ymm3
vmovdqu64 ymmword ptr [rdi+11648], ymm4
vmovdqu64 ymmword ptr [rdi+11680], ymm5
vmovdqu64 ymmword ptr [rdi+11712], ymm6
vmovdqu64 ymmword ptr [rdi+11744], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8968]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10248]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9000]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10280]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9032]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10312]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9064]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10344]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9096]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10376]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9128]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10408]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9160]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10440]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9192]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10472]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8936]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11776], ymm0
vmovdqu64 ymmword ptr [rdi+11808], ymm1
vmovdqu64 ymmword ptr [rdi+11840], ymm2
vmovdqu64 ymmword ptr [rdi+11872], ymm3
vmovdqu64 ymmword ptr [rdi+11904], ymm4
vmovdqu64 ymmword ptr [rdi+11936], ymm5
vmovdqu64 ymmword ptr [rdi+11968], ymm6
vmovdqu64 ymmword ptr [rdi+12000], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8968]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10248]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9000]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10280]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9032]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10312]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9064]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10344]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9096]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10376]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9128]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10408]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9160]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10440]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9192]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10472]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8936]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12032], ymm0
vmovdqu64 ymmword ptr [rdi+12064], ymm1
vmovdqu64 ymmword ptr [rdi+12096], ymm2
vmovdqu64 ymmword ptr [rdi+12128], ymm3
vmovdqu64 ymmword ptr [rdi+12160], ymm4
vmovdqu64 ymmword ptr [rdi+12192], ymm5
vmovdqu64 ymmword ptr [rdi+12224], ymm6
vmovdqu64 ymmword ptr [rdi+12256], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8976]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10256]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9008]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10288]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9040]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10320]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9072]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10352]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9104]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10384]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9136]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10416]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9168]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10448]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9200]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10480]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8944]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12288], ymm0
vmovdqu64 ymmword ptr [rdi+12320], ymm1
vmovdqu64 ymmword ptr [rdi+12352], ymm2
vmovdqu64 ymmword ptr [rdi+12384], ymm3
vmovdqu64 ymmword ptr [rdi+12416], ymm4
vmovdqu64 ymmword ptr [rdi+12448], ymm5
vmovdqu64 ymmword ptr [rdi+12480], ymm6
vmovdqu64 ymmword ptr [rdi+12512], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8976]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10256]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9008]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10288]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9040]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10320]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9072]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10352]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9104]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10384]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9136]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10416]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9168]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10448]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9200]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10480]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8944]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12544], ymm0
vmovdqu64 ymmword ptr [rdi+12576], ymm1
vmovdqu64 ymmword ptr [rdi+12608], ymm2
vmovdqu64 ymmword ptr [rdi+12640], ymm3
vmovdqu64 ymmword ptr [rdi+12672], ymm4
vmovdqu64 ymmword ptr [rdi+12704], ymm5
vmovdqu64 ymmword ptr [rdi+12736], ymm6
vmovdqu64 ymmword ptr [rdi+12768], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8984]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10264]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9016]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10296]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9048]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10328]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9080]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10360]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9112]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10392]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9144]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10424]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9176]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10456]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9208]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10488]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8952]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12800], ymm0
vmovdqu64 ymmword ptr [rdi+12832], ymm1
vmovdqu64 ymmword ptr [rdi+12864], ymm2
vmovdqu64 ymmword ptr [rdi+12896], ymm3
vmovdqu64 ymmword ptr [rdi+12928], ymm4
vmovdqu64 ymmword ptr [rdi+12960], ymm5
vmovdqu64 ymmword ptr [rdi+12992], ymm6
vmovdqu64 ymmword ptr [rdi+13024], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8984]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10264]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9016]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10296]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9048]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10328]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9080]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10360]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9112]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10392]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9144]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10424]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9176]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10456]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9208]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10488]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8952]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+13056], ymm0
vmovdqu64 ymmword ptr [rdi+13088], ymm1
vmovdqu64 ymmword ptr [rdi+13120], ymm2
vmovdqu64 ymmword ptr [rdi+13152], ymm3
vmovdqu64 ymmword ptr [rdi+13184], ymm4
vmovdqu64 ymmword ptr [rdi+13216], ymm5
vmovdqu64 ymmword ptr [rdi+13248], ymm6
vmovdqu64 ymmword ptr [rdi+13280], ymm7
vpbroadcastq ymm0 {{k3}} {{z}}, qword ptr [rdi+12288]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+11264]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+11776]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+12800]{{1to4}}
vpbroadcastq ymm8 {{k3}} {{z}}, qword ptr [rdi+12544]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+11520]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+12032]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13056]{{1to4}}
vpbroadcastq ymm1 {{k3}} {{z}}, qword ptr [rdi+12320]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+11296]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+11808]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+12832]{{1to4}}
vpbroadcastq ymm9 {{k3}} {{z}}, qword ptr [rdi+12576]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+11552]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+12064]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13088]{{1to4}}
vpbroadcastq ymm2 {{k3}} {{z}}, qword ptr [rdi+12352]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+11328]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+11840]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+12864]{{1to4}}
vpbroadcastq ymm10 {{k3}} {{z}}, qword ptr [rdi+12608]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+11584]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+12096]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13120]{{1to4}}
vpbroadcastq ymm3 {{k3}} {{z}}, qword ptr [rdi+12384]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+11360]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+11872]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+12896]{{1to4}}
vpbroadcastq ymm11 {{k3}} {{z}}, qword ptr [rdi+12640]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+11616]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+12128]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13152]{{1to4}}
vpbroadcastq ymm4 {{k3}} {{z}}, qword ptr [rdi+12416]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+11392]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+11904]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+12928]{{1to4}}
vpbroadcastq ymm12 {{k3}} {{z}}, qword ptr [rdi+12672]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+11648]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+12160]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13184]{{1to4}}
vpbroadcastq ymm5 {{k3}} {{z}}, qword ptr [rdi+12448]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+11424]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+11936]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+12960]{{1to4}}
vpbroadcastq ymm13 {{k3}} {{z}}, qword ptr [rdi+12704]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+11680]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+12192]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13216]{{1to4}}
vpbroadcastq ymm6 {{k3}} {{z}}, qword ptr [rdi+12480]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+11456]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+11968]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+12992]{{1to4}}
vpbroadcastq ymm14 {{k3}} {{z}}, qword ptr [rdi+12736]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+11712]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+12224]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13248]{{1to4}}
vpbroadcastq ymm7 {{k3}} {{z}}, qword ptr [rdi+12512]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+11488]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+12000]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13024]{{1to4}}
vpbroadcastq ymm15 {{k3}} {{z}}, qword ptr [rdi+12768]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+11744]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+12256]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13280]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11264], ymm0
vmovdqu64 ymmword ptr [rdi+11296], ymm1
vmovdqu64 ymmword ptr [rdi+11328], ymm2
vmovdqu64 ymmword ptr [rdi+11360], ymm3
vmovdqu64 ymmword ptr [rdi+11392], ymm4
vmovdqu64 ymmword ptr [rdi+11424], ymm5
vmovdqu64 ymmword ptr [rdi+11456], ymm6
vmovdqu64 ymmword ptr [rdi+11488], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+9472]
vmovdqu64 ymm8, ymmword ptr [rdi+11264]
vmovdqu64 ymm1, ymmword ptr [rdi+9504]
vmovdqu64 ymm9, ymmword ptr [rdi+11296]
vmovdqu64 ymm2, ymmword ptr [rdi+9536]
vmovdqu64 ymm10, ymmword ptr [rdi+11328]
vmovdqu64 ymm3, ymmword ptr [rdi+9568]
vmovdqu64 ymm11, ymmword ptr [rdi+11360]
vmovdqu64 ymm4, ymmword ptr [rdi+9600]
vmovdqu64 ymm12, ymmword ptr [rdi+11392]
vmovdqu64 ymm5, ymmword ptr [rdi+9632]
vmovdqu64 ymm13, ymmword ptr [rdi+11424]
vmovdqu64 ymm6, ymmword ptr [rdi+9664]
vmovdqu64 ymm14, ymmword ptr [rdi+11456]
vmovdqu64 ymm7, ymmword ptr [rdi+9696]
vmovdqu64 ymm15, ymmword ptr [rdi+11488]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11520], ymm0
vmovdqu64 ymmword ptr [rdi+11552], ymm1
vmovdqu64 ymmword ptr [rdi+11584], ymm2
vmovdqu64 ymmword ptr [rdi+11616], ymm3
vmovdqu64 ymmword ptr [rdi+11648], ymm4
vmovdqu64 ymmword ptr [rdi+11680], ymm5
vmovdqu64 ymmword ptr [rdi+11712], ymm6
vmovdqu64 ymmword ptr [rdi+11744], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11520]
vmovdqu64 ymm8, ymmword ptr [rdi+9216]
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+8192]{{1to4}}
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+8192]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+8200]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+8200]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+8208]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+8208]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+8216]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+8216]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+4000]
vmovdqu64 ymm1, ymmword ptr [rdi+11552]
vmovdqu64 ymm9, ymmword ptr [rdi+9248]
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+8224]{{1to4}}
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+8224]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+8232]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+8232]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+8240]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+8240]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+8248]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+8248]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+4032]
vmovdqu64 ymm2, ymmword ptr [rdi+11584]
vmovdqu64 ymm10, ymmword ptr [rdi+9280]
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+8256]{{1to4}}
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+8256]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+8264]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+8264]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+8272]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+8272]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+8280]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+8280]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+4064]
vmovdqu64 ymm3, ymmword ptr [rdi+11616]
vmovdqu64 ymm11, ymmword ptr [rdi+9312]
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+8288]{{1to4}}
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+8288]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+8296]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+8296]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+8304]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+8304]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+8312]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+8312]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+4096]
vmovdqu64 ymm4, ymmword ptr [rdi+11648]
vmovdqu64 ymm12, ymmword ptr [rdi+9344]
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+8320]{{1to4}}
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+8320]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+8328]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+8328]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+8336]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+8336]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+8344]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+8344]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+4128]
vmovdqu64 ymm5, ymmword ptr [rdi+11680]
vmovdqu64 ymm13, ymmword ptr [rdi+9376]
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+8352]{{1to4}}
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+8352]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+8360]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+8360]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+8368]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+8368]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+8376]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+8376]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+4160]
vmovdqu64 ymm6, ymmword ptr [rdi+11712]
vmovdqu64 ymm14, ymmword ptr [rdi+9408]
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+8384]{{1to4}}
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+8384]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+8392]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+8392]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+8400]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+8400]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+8408]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+8408]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+4192]
vmovdqu64 ymm7, ymmword ptr [rdi+11744]
vmovdqu64 ymm15, ymmword ptr [rdi+9440]
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+8416]{{1to4}}
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+8416]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+8424]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+8424]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+8432]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+8432]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+8440]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+8440]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+4224]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8192], ymm0
vmovdqu64 ymmword ptr [rdi+8224], ymm1
vmovdqu64 ymmword ptr [rdi+8256], ymm2
vmovdqu64 ymmword ptr [rdi+8288], ymm3
vmovdqu64 ymmword ptr [rdi+8320], ymm4
vmovdqu64 ymmword ptr [rdi+8352], ymm5
vmovdqu64 ymmword ptr [rdi+8384], ymm6
vmovdqu64 ymmword ptr [rdi+8416], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8192]
vpermq ymm8, ymmword ptr [rdi+8192], 177
vmovdqu64 ymm1, ymmword ptr [rdi+8224]
vpermq ymm9, ymmword ptr [rdi+8224], 177
vmovdqu64 ymm2, ymmword ptr [rdi+8256]
vpermq ymm10, ymmword ptr [rdi+8256], 177
vmovdqu64 ymm3, ymmword ptr [rdi+8288]
vpermq ymm11, ymmword ptr [rdi+8288], 177
vmovdqu64 ymm4, ymmword ptr [rdi+8320]
vpermq ymm12, ymmword ptr [rdi+8320], 177
vmovdqu64 ymm5, ymmword ptr [rdi+8352]
vpermq ymm13, ymmword ptr [rdi+8352], 177
vmovdqu64 ymm6, ymmword ptr [rdi+8384]
vpermq ymm14, ymmword ptr [rdi+8384], 177
vmovdqu64 ymm7, ymmword ptr [rdi+8416]
vpermq ymm15, ymmword ptr [rdi+8416], 177
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9216], ymm0
vmovdqu64 ymmword ptr [rdi+9248], ymm1
vmovdqu64 ymmword ptr [rdi+9280], ymm2
vmovdqu64 ymmword ptr [rdi+9312], ymm3
vmovdqu64 ymmword ptr [rdi+9344], ymm4
vmovdqu64 ymmword ptr [rdi+9376], ymm5
vmovdqu64 ymmword ptr [rdi+9408], ymm6
vmovdqu64 ymmword ptr [rdi+9440], ymm7
vpermq ymm0, ymmword ptr [rdi+8192], 177
vpermq ymm8, ymmword ptr [rdi+9216], 78
vpermq ymm1, ymmword ptr [rdi+8224], 177
vpermq ymm9, ymmword ptr [rdi+9248], 78
vpermq ymm2, ymmword ptr [rdi+8256], 177
vpermq ymm10, ymmword ptr [rdi+9280], 78
vpermq ymm3, ymmword ptr [rdi+8288], 177
vpermq ymm11, ymmword ptr [rdi+9312], 78
vpermq ymm4, ymmword ptr [rdi+8320], 177
vpermq ymm12, ymmword ptr [rdi+9344], 78
vpermq ymm5, ymmword ptr [rdi+8352], 177
vpermq ymm13, ymmword ptr [rdi+9376], 78
vpermq ymm6, ymmword ptr [rdi+8384], 177
vpermq ymm14, ymmword ptr [rdi+9408], 78
vpermq ymm7, ymmword ptr [rdi+8416], 177
vpermq ymm15, ymmword ptr [rdi+9440], 78
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8192], ymm0
vmovdqu64 ymmword ptr [rdi+8224], ymm1
vmovdqu64 ymmword ptr [rdi+8256], ymm2
vmovdqu64 ymmword ptr [rdi+8288], ymm3
vmovdqu64 ymmword ptr [rdi+8320], ymm4
vmovdqu64 ymmword ptr [rdi+8352], ymm5
vmovdqu64 ymmword ptr [rdi+8384], ymm6
vmovdqu64 ymmword ptr [rdi+8416], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11008]
vmovdqu64 ymm8, ymmword ptr [rdi+8192]
vmovdqu64 ymm1, ymmword ptr [rdi+11040]
vmovdqu64 ymm9, ymmword ptr [rdi+8224]
vmovdqu64 ymm2, ymmword ptr [rdi+11072]
vmovdqu64 ymm10, ymmword ptr [rdi+8256]
vmovdqu64 ymm3, ymmword ptr [rdi+11104]
vmovdqu64 ymm11, ymmword ptr [rdi+8288]
vmovdqu64 ymm4, ymmword ptr [rdi+11136]
vmovdqu64 ymm12, ymmword ptr [rdi+8320]
vmovdqu64 ymm5, ymmword ptr [rdi+11168]
vmovdqu64 ymm13, ymmword ptr [rdi+8352]
vmovdqu64 ymm6, ymmword ptr [rdi+11200]
vmovdqu64 ymm14, ymmword ptr [rdi+8384]
vmovdqu64 ymm7, ymmword ptr [rdi+11232]
vmovdqu64 ymm15, ymmword ptr [rdi+8416]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8192], ymm0
vmovdqu64 ymmword ptr [rdi+8224], ymm1
vmovdqu64 ymmword ptr [rdi+8256], ymm2
vmovdqu64 ymmword ptr [rdi+8288], ymm3
vmovdqu64 ymmword ptr [rdi+8320], ymm4
vmovdqu64 ymmword ptr [rdi+8352], ymm5
vmovdqu64 ymmword ptr [rdi+8384], ymm6
vmovdqu64 ymmword ptr [rdi+8416], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8192]
vmovdqu64 ymm8, ymmword ptr [rdi+11520]
vmovdqu64 ymm1, ymmword ptr [rdi+8224]
vmovdqu64 ymm9, ymmword ptr [rdi+11552]
vmovdqu64 ymm2, ymmword ptr [rdi+8256]
vmovdqu64 ymm10, ymmword ptr [rdi+11584]
vmovdqu64 ymm3, ymmword ptr [rdi+8288]
vmovdqu64 ymm11, ymmword ptr [rdi+11616]
vmovdqu64 ymm4, ymmword ptr [rdi+8320]
vmovdqu64 ymm12, ymmword ptr [rdi+11648]
vmovdqu64 ymm5, ymmword ptr [rdi+8352]
vmovdqu64 ymm13, ymmword ptr [rdi+11680]
vmovdqu64 ymm6, ymmword ptr [rdi+8384]
vmovdqu64 ymm14, ymmword ptr [rdi+11712]
vmovdqu64 ymm7, ymmword ptr [rdi+8416]
vmovdqu64 ymm15, ymmword ptr [rdi+11744]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11008], ymm0
vmovdqu64 ymmword ptr [rdi+11040], ymm1
vmovdqu64 ymmword ptr [rdi+11072], ymm2
vmovdqu64 ymmword ptr [rdi+11104], ymm3
vmovdqu64 ymmword ptr [rdi+11136], ymm4
vmovdqu64 ymmword ptr [rdi+11168], ymm5
vmovdqu64 ymmword ptr [rdi+11200], ymm6
vmovdqu64 ymmword ptr [rdi+11232], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8192]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8192]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8192]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8200]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8200]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8200]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8208]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8208]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8208]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8216]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8216]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8216]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+11264]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8224]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8224]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8224]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8232]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8232]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8232]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8240]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8240]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8240]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8248]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8248]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8248]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+11296]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8256]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8256]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8256]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8264]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8264]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8264]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8272]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8272]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8272]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8280]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8280]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8280]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+11328]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8288]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8288]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8288]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8296]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8296]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8296]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8304]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8304]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8304]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8312]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8312]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8312]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+11360]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8320]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8320]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8320]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8328]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8328]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8328]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8336]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8336]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8336]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8344]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8344]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8344]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+11392]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8352]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8352]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8352]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8360]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8360]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8360]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8368]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8368]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8368]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8376]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8376]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8376]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+11424]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8384]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8384]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8384]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8392]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8392]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8392]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8400]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8400]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8400]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8408]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8408]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8408]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+11456]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8416]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8416]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8416]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8424]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8424]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8424]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8432]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8432]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8432]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8440]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8440]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8440]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+11488]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11264], ymm0
vmovdqu64 ymmword ptr [rdi+11296], ymm1
vmovdqu64 ymmword ptr [rdi+11328], ymm2
vmovdqu64 ymmword ptr [rdi+11360], ymm3
vmovdqu64 ymmword ptr [rdi+11392], ymm4
vmovdqu64 ymmword ptr [rdi+11424], ymm5
vmovdqu64 ymmword ptr [rdi+11456], ymm6
vmovdqu64 ymmword ptr [rdi+11488], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8192]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8192]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8192]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8200]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8200]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8200]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8208]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8208]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8208]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8216]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8216]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8216]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+9472]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8224]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8224]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8224]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8232]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8232]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8232]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8240]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8240]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8240]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8248]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8248]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8248]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+9504]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8256]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8256]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8256]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8264]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8264]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8264]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8272]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8272]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8272]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8280]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8280]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8280]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+9536]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8288]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8288]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8288]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8296]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8296]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8296]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8304]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8304]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8304]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8312]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8312]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8312]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+9568]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8320]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8320]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8320]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8328]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8328]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8328]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8336]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8336]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8336]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8344]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8344]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8344]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+9600]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8352]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8352]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8352]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8360]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8360]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8360]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8368]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8368]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8368]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8376]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8376]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8376]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+9632]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8384]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8384]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8384]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8392]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8392]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8392]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8400]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8400]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8400]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8408]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8408]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8408]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+9664]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8416]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8416]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8416]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8424]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8424]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8424]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8432]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8432]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8432]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8440]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8440]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8440]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+9696]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8192], ymm0
vmovdqu64 ymmword ptr [rdi+8224], ymm1
vmovdqu64 ymmword ptr [rdi+8256], ymm2
vmovdqu64 ymmword ptr [rdi+8288], ymm3
vmovdqu64 ymmword ptr [rdi+8320], ymm4
vmovdqu64 ymmword ptr [rdi+8352], ymm5
vmovdqu64 ymmword ptr [rdi+8384], ymm6
vmovdqu64 ymmword ptr [rdi+8416], ymm7
vmovdqu64 ymm0 {{k1}} {{z}}, ymmword ptr [rdi+8704]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8960]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10240]{{1to4}}
vmovdqu64 ymm1 {{k1}} {{z}}, ymmword ptr [rdi+8736]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8992]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10272]{{1to4}}
vmovdqu64 ymm2 {{k1}} {{z}}, ymmword ptr [rdi+8768]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9024]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10304]{{1to4}}
vmovdqu64 ymm3 {{k1}} {{z}}, ymmword ptr [rdi+8800]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9056]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10336]{{1to4}}
vmovdqu64 ymm4 {{k1}} {{z}}, ymmword ptr [rdi+8832]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9088]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10368]{{1to4}}
vmovdqu64 ymm5 {{k1}} {{z}}, ymmword ptr [rdi+8864]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9120]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10400]{{1to4}}
vmovdqu64 ymm6 {{k1}} {{z}}, ymmword ptr [rdi+8896]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9152]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10432]{{1to4}}
vmovdqu64 ymm7 {{k1}} {{z}}, ymmword ptr [rdi+8928]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9184]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10464]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+9472], ymm0
vmovdqu64 ymmword ptr [rdi+9504], ymm1
vmovdqu64 ymmword ptr [rdi+9536], ymm2
vmovdqu64 ymmword ptr [rdi+9568], ymm3
vmovdqu64 ymmword ptr [rdi+9600], ymm4
vmovdqu64 ymmword ptr [rdi+9632], ymm5
vmovdqu64 ymmword ptr [rdi+9664], ymm6
vmovdqu64 ymmword ptr [rdi+9696], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8712]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8968]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10248]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+8744]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9000]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10280]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+8776]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9032]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10312]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+8808]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9064]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10344]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+8840]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9096]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10376]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+8872]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9128]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10408]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+8904]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9160]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10440]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+8936]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9192]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10472]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11520], ymm0
vmovdqu64 ymmword ptr [rdi+11552], ymm1
vmovdqu64 ymmword ptr [rdi+11584], ymm2
vmovdqu64 ymmword ptr [rdi+11616], ymm3
vmovdqu64 ymmword ptr [rdi+11648], ymm4
vmovdqu64 ymmword ptr [rdi+11680], ymm5
vmovdqu64 ymmword ptr [rdi+11712], ymm6
vmovdqu64 ymmword ptr [rdi+11744], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8720]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8976]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10256]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+8752]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9008]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10288]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+8784]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9040]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10320]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+8816]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9072]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10352]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+8848]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9104]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10384]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+8880]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9136]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10416]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+8912]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9168]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10448]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+8944]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9200]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10480]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11776], ymm0
vmovdqu64 ymmword ptr [rdi+11808], ymm1
vmovdqu64 ymmword ptr [rdi+11840], ymm2
vmovdqu64 ymmword ptr [rdi+11872], ymm3
vmovdqu64 ymmword ptr [rdi+11904], ymm4
vmovdqu64 ymmword ptr [rdi+11936], ymm5
vmovdqu64 ymmword ptr [rdi+11968], ymm6
vmovdqu64 ymmword ptr [rdi+12000], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8728]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8984]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10264]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+8760]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9016]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10296]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+8792]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9048]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10328]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+8824]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9080]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10360]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+8856]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9112]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10392]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+8888]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9144]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10424]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+8920]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9176]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10456]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+8952]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9208]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10488]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12032], ymm0
vmovdqu64 ymmword ptr [rdi+12064], ymm1
vmovdqu64 ymmword ptr [rdi+12096], ymm2
vmovdqu64 ymmword ptr [rdi+12128], ymm3
vmovdqu64 ymmword ptr [rdi+12160], ymm4
vmovdqu64 ymmword ptr [rdi+12192], ymm5
vmovdqu64 ymmword ptr [rdi+12224], ymm6
vmovdqu64 ymmword ptr [rdi+12256], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11264]
vpbroadcastq ymm8 {{k2}} {{z}}, qword ptr [rdi+11520]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+9472]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+11776]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+12032]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+11296]
vpbroadcastq ymm9 {{k2}} {{z}}, qword ptr [rdi+11552]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+9504]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+11808]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+12064]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+11328]
vpbroadcastq ymm10 {{k2}} {{z}}, qword ptr [rdi+11584]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+9536]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+11840]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+12096]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+11360]
vpbroadcastq ymm11 {{k2}} {{z}}, qword ptr [rdi+11616]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+9568]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+11872]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+12128]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+11392]
vpbroadcastq ymm12 {{k2}} {{z}}, qword ptr [rdi+11648]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+9600]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+11904]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+12160]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+11424]
vpbroadcastq ymm13 {{k2}} {{z}}, qword ptr [rdi+11680]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+9632]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+11936]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+12192]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+11456]
vpbroadcastq ymm14 {{k2}} {{z}}, qword ptr [rdi+11712]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+9664]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+11968]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+12224]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+11488]
vpbroadcastq ymm15 {{k2}} {{z}}, qword ptr [rdi+11744]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+9696]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+12000]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+12256]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9472], ymm0
vmovdqu64 ymmword ptr [rdi+9504], ymm1
vmovdqu64 ymmword ptr [rdi+9536], ymm2
vmovdqu64 ymmword ptr [rdi+9568], ymm3
vmovdqu64 ymmword ptr [rdi+9600], ymm4
vmovdqu64 ymmword ptr [rdi+9632], ymm5
vmovdqu64 ymmword ptr [rdi+9664], ymm6
vmovdqu64 ymmword ptr [rdi+9696], ymm7
vmovdqu64 ymm0 {{k1}} {{z}}, ymmword ptr [rdi+8960]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10240]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vmovdqu64 ymm1 {{k1}} {{z}}, ymmword ptr [rdi+8992]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10272]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vmovdqu64 ymm2 {{k1}} {{z}}, ymmword ptr [rdi+9024]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10304]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vmovdqu64 ymm3 {{k1}} {{z}}, ymmword ptr [rdi+9056]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10336]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vmovdqu64 ymm4 {{k1}} {{z}}, ymmword ptr [rdi+9088]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10368]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vmovdqu64 ymm5 {{k1}} {{z}}, ymmword ptr [rdi+9120]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10400]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vmovdqu64 ymm6 {{k1}} {{z}}, ymmword ptr [rdi+9152]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10432]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vmovdqu64 ymm7 {{k1}} {{z}}, ymmword ptr [rdi+9184]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10464]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11520], ymm0
vmovdqu64 ymmword ptr [rdi+11552], ymm1
vmovdqu64 ymmword ptr [rdi+11584], ymm2
vmovdqu64 ymmword ptr [rdi+11616], ymm3
vmovdqu64 ymmword ptr [rdi+11648], ymm4
vmovdqu64 ymmword ptr [rdi+11680], ymm5
vmovdqu64 ymmword ptr [rdi+11712], ymm6
vmovdqu64 ymmword ptr [rdi+11744], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8968]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10248]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9000]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10280]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9032]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10312]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9064]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10344]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9096]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10376]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9128]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10408]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9160]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10440]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9192]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10472]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8936]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11776], ymm0
vmovdqu64 ymmword ptr [rdi+11808], ymm1
vmovdqu64 ymmword ptr [rdi+11840], ymm2
vmovdqu64 ymmword ptr [rdi+11872], ymm3
vmovdqu64 ymmword ptr [rdi+11904], ymm4
vmovdqu64 ymmword ptr [rdi+11936], ymm5
vmovdqu64 ymmword ptr [rdi+11968], ymm6
vmovdqu64 ymmword ptr [rdi+12000], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8976]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10256]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9008]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10288]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9040]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10320]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9072]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10352]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9104]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10384]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9136]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10416]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9168]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10448]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9200]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10480]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8944]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12032], ymm0
vmovdqu64 ymmword ptr [rdi+12064], ymm1
vmovdqu64 ymmword ptr [rdi+12096], ymm2
vmovdqu64 ymmword ptr [rdi+12128], ymm3
vmovdqu64 ymmword ptr [rdi+12160], ymm4
vmovdqu64 ymmword ptr [rdi+12192], ymm5
vmovdqu64 ymmword ptr [rdi+12224], ymm6
vmovdqu64 ymmword ptr [rdi+12256], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8984]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10264]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9016]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10296]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9048]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10328]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9080]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10360]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9112]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10392]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9144]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10424]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9176]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10456]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9208]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10488]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8952]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12288], ymm0
vmovdqu64 ymmword ptr [rdi+12320], ymm1
vmovdqu64 ymmword ptr [rdi+12352], ymm2
vmovdqu64 ymmword ptr [rdi+12384], ymm3
vmovdqu64 ymmword ptr [rdi+12416], ymm4
vmovdqu64 ymmword ptr [rdi+12448], ymm5
vmovdqu64 ymmword ptr [rdi+12480], ymm6
vmovdqu64 ymmword ptr [rdi+12512], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11264]
vpbroadcastq ymm8 {{k2}} {{z}}, qword ptr [rdi+11776]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+11520]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+12032]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+12288]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+11296]
vpbroadcastq ymm9 {{k2}} {{z}}, qword ptr [rdi+11808]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+11552]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+12064]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+12320]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+11328]
vpbroadcastq ymm10 {{k2}} {{z}}, qword ptr [rdi+11840]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+11584]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+12096]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+12352]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+11360]
vpbroadcastq ymm11 {{k2}} {{z}}, qword ptr [rdi+11872]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+11616]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+12128]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+12384]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+11392]
vpbroadcastq ymm12 {{k2}} {{z}}, qword ptr [rdi+11904]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+11648]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+12160]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+12416]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+11424]
vpbroadcastq ymm13 {{k2}} {{z}}, qword ptr [rdi+11936]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+11680]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+12192]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+12448]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+11456]
vpbroadcastq ymm14 {{k2}} {{z}}, qword ptr [rdi+11968]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+11712]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+12224]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+12480]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+11488]
vpbroadcastq ymm15 {{k2}} {{z}}, qword ptr [rdi+12000]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+11744]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+12256]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+12512]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11264], ymm0
vmovdqu64 ymmword ptr [rdi+11296], ymm1
vmovdqu64 ymmword ptr [rdi+11328], ymm2
vmovdqu64 ymmword ptr [rdi+11360], ymm3
vmovdqu64 ymmword ptr [rdi+11392], ymm4
vmovdqu64 ymmword ptr [rdi+11424], ymm5
vmovdqu64 ymmword ptr [rdi+11456], ymm6
vmovdqu64 ymmword ptr [rdi+11488], ymm7
vmovdqu64 ymm0 {{k1}} {{z}}, ymmword ptr [rdi+8960]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10240]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vmovdqu64 ymm1 {{k1}} {{z}}, ymmword ptr [rdi+8992]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10272]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vmovdqu64 ymm2 {{k1}} {{z}}, ymmword ptr [rdi+9024]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10304]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vmovdqu64 ymm3 {{k1}} {{z}}, ymmword ptr [rdi+9056]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10336]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vmovdqu64 ymm4 {{k1}} {{z}}, ymmword ptr [rdi+9088]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10368]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vmovdqu64 ymm5 {{k1}} {{z}}, ymmword ptr [rdi+9120]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10400]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vmovdqu64 ymm6 {{k1}} {{z}}, ymmword ptr [rdi+9152]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10432]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vmovdqu64 ymm7 {{k1}} {{z}}, ymmword ptr [rdi+9184]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10464]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11520], ymm0
vmovdqu64 ymmword ptr [rdi+11552], ymm1
vmovdqu64 ymmword ptr [rdi+11584], ymm2
vmovdqu64 ymmword ptr [rdi+11616], ymm3
vmovdqu64 ymmword ptr [rdi+11648], ymm4
vmovdqu64 ymmword ptr [rdi+11680], ymm5
vmovdqu64 ymmword ptr [rdi+11712], ymm6
vmovdqu64 ymmword ptr [rdi+11744], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8968]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10248]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9000]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10280]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9032]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10312]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9064]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10344]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9096]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10376]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9128]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10408]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9160]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10440]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9192]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10472]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8936]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11776], ymm0
vmovdqu64 ymmword ptr [rdi+11808], ymm1
vmovdqu64 ymmword ptr [rdi+11840], ymm2
vmovdqu64 ymmword ptr [rdi+11872], ymm3
vmovdqu64 ymmword ptr [rdi+11904], ymm4
vmovdqu64 ymmword ptr [rdi+11936], ymm5
vmovdqu64 ymmword ptr [rdi+11968], ymm6
vmovdqu64 ymmword ptr [rdi+12000], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8976]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10256]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9008]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10288]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9040]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10320]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9072]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10352]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9104]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10384]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9136]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10416]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9168]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10448]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9200]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10480]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8944]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12032], ymm0
vmovdqu64 ymmword ptr [rdi+12064], ymm1
vmovdqu64 ymmword ptr [rdi+12096], ymm2
vmovdqu64 ymmword ptr [rdi+12128], ymm3
vmovdqu64 ymmword ptr [rdi+12160], ymm4
vmovdqu64 ymmword ptr [rdi+12192], ymm5
vmovdqu64 ymmword ptr [rdi+12224], ymm6
vmovdqu64 ymmword ptr [rdi+12256], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8984]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10264]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9016]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10296]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9048]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10328]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9080]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10360]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9112]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10392]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9144]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10424]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9176]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10456]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9208]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10488]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8952]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12288], ymm0
vmovdqu64 ymmword ptr [rdi+12320], ymm1
vmovdqu64 ymmword ptr [rdi+12352], ymm2
vmovdqu64 ymmword ptr [rdi+12384], ymm3
vmovdqu64 ymmword ptr [rdi+12416], ymm4
vmovdqu64 ymmword ptr [rdi+12448], ymm5
vmovdqu64 ymmword ptr [rdi+12480], ymm6
vmovdqu64 ymmword ptr [rdi+12512], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8192]
vpbroadcastq ymm8 {{k4}} {{z}}, qword ptr [rdi+12288]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+11520]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+11776]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+12032]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+8224]
vpbroadcastq ymm9 {{k4}} {{z}}, qword ptr [rdi+12320]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+11552]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+11808]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+12064]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+8256]
vpbroadcastq ymm10 {{k4}} {{z}}, qword ptr [rdi+12352]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+11584]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+11840]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+12096]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+8288]
vpbroadcastq ymm11 {{k4}} {{z}}, qword ptr [rdi+12384]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+11616]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+11872]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+12128]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+8320]
vpbroadcastq ymm12 {{k4}} {{z}}, qword ptr [rdi+12416]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+11648]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+11904]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+12160]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+8352]
vpbroadcastq ymm13 {{k4}} {{z}}, qword ptr [rdi+12448]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+11680]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+11936]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+12192]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+8384]
vpbroadcastq ymm14 {{k4}} {{z}}, qword ptr [rdi+12480]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+11712]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+11968]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+12224]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+8416]
vpbroadcastq ymm15 {{k4}} {{z}}, qword ptr [rdi+12512]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+11744]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+12000]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+12256]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11520], ymm0
vmovdqu64 ymmword ptr [rdi+11552], ymm1
vmovdqu64 ymmword ptr [rdi+11584], ymm2
vmovdqu64 ymmword ptr [rdi+11616], ymm3
vmovdqu64 ymmword ptr [rdi+11648], ymm4
vmovdqu64 ymmword ptr [rdi+11680], ymm5
vmovdqu64 ymmword ptr [rdi+11712], ymm6
vmovdqu64 ymmword ptr [rdi+11744], ymm7
vmovdqu64 ymm0 {{k1}} {{z}}, ymmword ptr [rdi+8960]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10240]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vmovdqu64 ymm1 {{k1}} {{z}}, ymmword ptr [rdi+8992]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10272]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vmovdqu64 ymm2 {{k1}} {{z}}, ymmword ptr [rdi+9024]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10304]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vmovdqu64 ymm3 {{k1}} {{z}}, ymmword ptr [rdi+9056]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10336]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vmovdqu64 ymm4 {{k1}} {{z}}, ymmword ptr [rdi+9088]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10368]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vmovdqu64 ymm5 {{k1}} {{z}}, ymmword ptr [rdi+9120]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10400]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vmovdqu64 ymm6 {{k1}} {{z}}, ymmword ptr [rdi+9152]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10432]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vmovdqu64 ymm7 {{k1}} {{z}}, ymmword ptr [rdi+9184]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10464]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11776], ymm0
vmovdqu64 ymmword ptr [rdi+11808], ymm1
vmovdqu64 ymmword ptr [rdi+11840], ymm2
vmovdqu64 ymmword ptr [rdi+11872], ymm3
vmovdqu64 ymmword ptr [rdi+11904], ymm4
vmovdqu64 ymmword ptr [rdi+11936], ymm5
vmovdqu64 ymmword ptr [rdi+11968], ymm6
vmovdqu64 ymmword ptr [rdi+12000], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8968]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10248]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9000]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10280]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9032]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10312]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9064]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10344]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9096]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10376]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9128]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10408]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9160]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10440]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9192]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10472]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8936]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12032], ymm0
vmovdqu64 ymmword ptr [rdi+12064], ymm1
vmovdqu64 ymmword ptr [rdi+12096], ymm2
vmovdqu64 ymmword ptr [rdi+12128], ymm3
vmovdqu64 ymmword ptr [rdi+12160], ymm4
vmovdqu64 ymmword ptr [rdi+12192], ymm5
vmovdqu64 ymmword ptr [rdi+12224], ymm6
vmovdqu64 ymmword ptr [rdi+12256], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8976]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10256]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9008]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10288]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9040]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10320]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9072]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10352]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9104]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10384]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9136]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10416]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9168]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10448]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9200]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10480]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8944]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12288], ymm0
vmovdqu64 ymmword ptr [rdi+12320], ymm1
vmovdqu64 ymmword ptr [rdi+12352], ymm2
vmovdqu64 ymmword ptr [rdi+12384], ymm3
vmovdqu64 ymmword ptr [rdi+12416], ymm4
vmovdqu64 ymmword ptr [rdi+12448], ymm5
vmovdqu64 ymmword ptr [rdi+12480], ymm6
vmovdqu64 ymmword ptr [rdi+12512], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+8984]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10264]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+9016]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10296]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+9048]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10328]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+9080]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10360]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+9112]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10392]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+9144]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10424]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+9176]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10456]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+9208]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10488]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8952]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12544], ymm0
vmovdqu64 ymmword ptr [rdi+12576], ymm1
vmovdqu64 ymmword ptr [rdi+12608], ymm2
vmovdqu64 ymmword ptr [rdi+12640], ymm3
vmovdqu64 ymmword ptr [rdi+12672], ymm4
vmovdqu64 ymmword ptr [rdi+12704], ymm5
vmovdqu64 ymmword ptr [rdi+12736], ymm6
vmovdqu64 ymmword ptr [rdi+12768], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8192]
vpbroadcastq ymm8 {{k3}} {{z}}, qword ptr [rdi+12288]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+11776]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+12032]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+12544]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+8224]
vpbroadcastq ymm9 {{k3}} {{z}}, qword ptr [rdi+12320]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+11808]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+12064]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+12576]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+8256]
vpbroadcastq ymm10 {{k3}} {{z}}, qword ptr [rdi+12352]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+11840]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+12096]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+12608]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+8288]
vpbroadcastq ymm11 {{k3}} {{z}}, qword ptr [rdi+12384]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+11872]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+12128]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+12640]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+8320]
vpbroadcastq ymm12 {{k3}} {{z}}, qword ptr [rdi+12416]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+11904]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+12160]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+12672]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+8352]
vpbroadcastq ymm13 {{k3}} {{z}}, qword ptr [rdi+12448]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+11936]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+12192]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+12704]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+8384]
vpbroadcastq ymm14 {{k3}} {{z}}, qword ptr [rdi+12480]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+11968]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+12224]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+12736]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+8416]
vpbroadcastq ymm15 {{k3}} {{z}}, qword ptr [rdi+12512]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+12000]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+12256]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+12768]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8192], ymm0
vmovdqu64 ymmword ptr [rdi+8224], ymm1
vmovdqu64 ymmword ptr [rdi+8256], ymm2
vmovdqu64 ymmword ptr [rdi+8288], ymm3
vmovdqu64 ymmword ptr [rdi+8320], ymm4
vmovdqu64 ymmword ptr [rdi+8352], ymm5
vmovdqu64 ymmword ptr [rdi+8384], ymm6
vmovdqu64 ymmword ptr [rdi+8416], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+11008]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+11008]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+11008]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+11016]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+11016]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+11016]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+11024]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+11024]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+11024]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+11032]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+11032]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+11032]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+11008]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+11040]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+11040]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+11040]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+11048]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+11048]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+11048]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+11056]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+11056]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+11056]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+11064]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+11064]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+11064]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+11040]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+11072]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+11072]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+11072]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+11080]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+11080]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+11080]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+11088]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+11088]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+11088]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+11096]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+11096]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+11096]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+11072]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+11104]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+11104]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+11104]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+11112]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+11112]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+11112]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+11120]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+11120]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+11120]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+11128]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+11128]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+11128]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+11104]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+11136]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+11136]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+11136]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+11144]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+11144]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+11144]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+11152]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+11152]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+11152]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+11160]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+11160]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+11160]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+11136]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+11168]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+11168]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+11168]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+11176]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+11176]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+11176]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+11184]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+11184]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+11184]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+11192]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+11192]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+11192]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+11168]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+11200]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+11200]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+11200]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+11208]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+11208]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+11208]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+11216]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+11216]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+11216]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+11224]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+11224]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+11224]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+11200]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+11232]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+11232]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+11232]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+11240]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+11240]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+11240]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+11248]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+11248]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+11248]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+11256]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+11256]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+11256]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+11232]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11776], ymm0
vmovdqu64 ymmword ptr [rdi+11808], ymm1
vmovdqu64 ymmword ptr [rdi+11840], ymm2
vmovdqu64 ymmword ptr [rdi+11872], ymm3
vmovdqu64 ymmword ptr [rdi+11904], ymm4
vmovdqu64 ymmword ptr [rdi+11936], ymm5
vmovdqu64 ymmword ptr [rdi+11968], ymm6
vmovdqu64 ymmword ptr [rdi+12000], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+11008]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+11008]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+11008]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+11016]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+11016]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+11016]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+11024]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+11024]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+11024]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+11032]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+11032]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+11032]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+11776]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+11040]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+11040]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+11040]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+11048]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+11048]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+11048]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+11056]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+11056]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+11056]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+11064]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+11064]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+11064]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+11808]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+11072]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+11072]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+11072]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+11080]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+11080]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+11080]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+11088]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+11088]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+11088]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+11096]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+11096]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+11096]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+11840]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+11104]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+11104]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+11104]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+11112]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+11112]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+11112]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+11120]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+11120]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+11120]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+11128]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+11128]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+11128]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+11872]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+11136]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+11136]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+11136]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+11144]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+11144]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+11144]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+11152]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+11152]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+11152]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+11160]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+11160]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+11160]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+11904]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+11168]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+11168]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+11168]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+11176]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+11176]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+11176]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+11184]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+11184]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+11184]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+11192]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+11192]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+11192]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+11936]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+11200]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+11200]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+11200]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+11208]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+11208]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+11208]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+11216]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+11216]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+11216]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+11224]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+11224]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+11224]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+11968]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+11232]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+11232]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+11232]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+11240]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+11240]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+11240]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+11248]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+11248]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+11248]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+11256]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+11256]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+11256]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+12000]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11008], ymm0
vmovdqu64 ymmword ptr [rdi+11040], ymm1
vmovdqu64 ymmword ptr [rdi+11072], ymm2
vmovdqu64 ymmword ptr [rdi+11104], ymm3
vmovdqu64 ymmword ptr [rdi+11136], ymm4
vmovdqu64 ymmword ptr [rdi+11168], ymm5
vmovdqu64 ymmword ptr [rdi+11200], ymm6
vmovdqu64 ymmword ptr [rdi+11232], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8960]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4256]
vmovdqu64 ymm8, ymmword ptr [rdi+11776]
vmovdqu64 ymm1, ymmword ptr [rdi+8992]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4288]
vmovdqu64 ymm9, ymmword ptr [rdi+11808]
vmovdqu64 ymm2, ymmword ptr [rdi+9024]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4320]
vmovdqu64 ymm10, ymmword ptr [rdi+11840]
vmovdqu64 ymm3, ymmword ptr [rdi+9056]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4352]
vmovdqu64 ymm11, ymmword ptr [rdi+11872]
vmovdqu64 ymm4, ymmword ptr [rdi+9088]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4384]
vmovdqu64 ymm12, ymmword ptr [rdi+11904]
vmovdqu64 ymm5, ymmword ptr [rdi+9120]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4416]
vmovdqu64 ymm13, ymmword ptr [rdi+11936]
vmovdqu64 ymm6, ymmword ptr [rdi+9152]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4448]
vmovdqu64 ymm14, ymmword ptr [rdi+11968]
vmovdqu64 ymm7, ymmword ptr [rdi+9184]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8936]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8944]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8952]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4480]
vmovdqu64 ymm15, ymmword ptr [rdi+12000]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+12032], ymm0
vmovdqu64 ymmword ptr [rdi+12064], ymm1
vmovdqu64 ymmword ptr [rdi+12096], ymm2
vmovdqu64 ymmword ptr [rdi+12128], ymm3
vmovdqu64 ymmword ptr [rdi+12160], ymm4
vmovdqu64 ymmword ptr [rdi+12192], ymm5
vmovdqu64 ymmword ptr [rdi+12224], ymm6
vmovdqu64 ymmword ptr [rdi+12256], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8960]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4512]
vmovdqu64 ymm8, ymmword ptr [rdi+11776]
vmovdqu64 ymm1, ymmword ptr [rdi+8992]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4544]
vmovdqu64 ymm9, ymmword ptr [rdi+11808]
vmovdqu64 ymm2, ymmword ptr [rdi+9024]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4576]
vmovdqu64 ymm10, ymmword ptr [rdi+11840]
vmovdqu64 ymm3, ymmword ptr [rdi+9056]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4608]
vmovdqu64 ymm11, ymmword ptr [rdi+11872]
vmovdqu64 ymm4, ymmword ptr [rdi+9088]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4640]
vmovdqu64 ymm12, ymmword ptr [rdi+11904]
vmovdqu64 ymm5, ymmword ptr [rdi+9120]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4672]
vmovdqu64 ymm13, ymmword ptr [rdi+11936]
vmovdqu64 ymm6, ymmword ptr [rdi+9152]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4704]
vmovdqu64 ymm14, ymmword ptr [rdi+11968]
vmovdqu64 ymm7, ymmword ptr [rdi+9184]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8936]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8944]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8952]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4736]
vmovdqu64 ymm15, ymmword ptr [rdi+12000]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8448], ymm0
vmovdqu64 ymmword ptr [rdi+8480], ymm1
vmovdqu64 ymmword ptr [rdi+8512], ymm2
vmovdqu64 ymmword ptr [rdi+8544], ymm3
vmovdqu64 ymmword ptr [rdi+8576], ymm4
vmovdqu64 ymmword ptr [rdi+8608], ymm5
vmovdqu64 ymmword ptr [rdi+8640], ymm6
vmovdqu64 ymmword ptr [rdi+8672], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7680]
vmovdqu64 ymm8, ymmword ptr [rdi+11008]
vmovdqu64 ymm1, ymmword ptr [rdi+7712]
vmovdqu64 ymm9, ymmword ptr [rdi+11040]
vmovdqu64 ymm2, ymmword ptr [rdi+7744]
vmovdqu64 ymm10, ymmword ptr [rdi+11072]
vmovdqu64 ymm3, ymmword ptr [rdi+7776]
vmovdqu64 ymm11, ymmword ptr [rdi+11104]
vmovdqu64 ymm4, ymmword ptr [rdi+7808]
vmovdqu64 ymm12, ymmword ptr [rdi+11136]
vmovdqu64 ymm5, ymmword ptr [rdi+7840]
vmovdqu64 ymm13, ymmword ptr [rdi+11168]
vmovdqu64 ymm6, ymmword ptr [rdi+7872]
vmovdqu64 ymm14, ymmword ptr [rdi+11200]
vmovdqu64 ymm7, ymmword ptr [rdi+7904]
vmovdqu64 ymm15, ymmword ptr [rdi+11232]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8704], ymm0
vmovdqu64 ymmword ptr [rdi+8736], ymm1
vmovdqu64 ymmword ptr [rdi+8768], ymm2
vmovdqu64 ymmword ptr [rdi+8800], ymm3
vmovdqu64 ymmword ptr [rdi+8832], ymm4
vmovdqu64 ymmword ptr [rdi+8864], ymm5
vmovdqu64 ymmword ptr [rdi+8896], ymm6
vmovdqu64 ymmword ptr [rdi+8928], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7936]
vmovdqu64 ymm8, ymmword ptr [rdi+11008]
vmovdqu64 ymm1, ymmword ptr [rdi+7968]
vmovdqu64 ymm9, ymmword ptr [rdi+11040]
vmovdqu64 ymm2, ymmword ptr [rdi+8000]
vmovdqu64 ymm10, ymmword ptr [rdi+11072]
vmovdqu64 ymm3, ymmword ptr [rdi+8032]
vmovdqu64 ymm11, ymmword ptr [rdi+11104]
vmovdqu64 ymm4, ymmword ptr [rdi+8064]
vmovdqu64 ymm12, ymmword ptr [rdi+11136]
vmovdqu64 ymm5, ymmword ptr [rdi+8096]
vmovdqu64 ymm13, ymmword ptr [rdi+11168]
vmovdqu64 ymm6, ymmword ptr [rdi+8128]
vmovdqu64 ymm14, ymmword ptr [rdi+11200]
vmovdqu64 ymm7, ymmword ptr [rdi+8160]
vmovdqu64 ymm15, ymmword ptr [rdi+11232]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+8960], ymm0
vmovdqu64 ymmword ptr [rdi+8992], ymm1
vmovdqu64 ymmword ptr [rdi+9024], ymm2
vmovdqu64 ymmword ptr [rdi+9056], ymm3
vmovdqu64 ymmword ptr [rdi+9088], ymm4
vmovdqu64 ymmword ptr [rdi+9120], ymm5
vmovdqu64 ymmword ptr [rdi+9152], ymm6
vmovdqu64 ymmword ptr [rdi+9184], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+9728]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+10240]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+10248]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+10256]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+10264]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4256]
vmovdqu64 ymm8, ymmword ptr [rdi+11776]
vmovdqu64 ymm1, ymmword ptr [rdi+9760]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+10272]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+10280]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+10288]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+10296]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4288]
vmovdqu64 ymm9, ymmword ptr [rdi+11808]
vmovdqu64 ymm2, ymmword ptr [rdi+9792]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+10304]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+10312]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+10320]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+10328]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4320]
vmovdqu64 ymm10, ymmword ptr [rdi+11840]
vmovdqu64 ymm3, ymmword ptr [rdi+9824]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+10336]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+10344]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+10352]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+10360]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4352]
vmovdqu64 ymm11, ymmword ptr [rdi+11872]
vmovdqu64 ymm4, ymmword ptr [rdi+9856]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+10368]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+10376]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+10384]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+10392]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4384]
vmovdqu64 ymm12, ymmword ptr [rdi+11904]
vmovdqu64 ymm5, ymmword ptr [rdi+9888]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+10400]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+10408]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+10416]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+10424]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4416]
vmovdqu64 ymm13, ymmword ptr [rdi+11936]
vmovdqu64 ymm6, ymmword ptr [rdi+9920]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+10432]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+10440]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+10448]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+10456]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4448]
vmovdqu64 ymm14, ymmword ptr [rdi+11968]
vmovdqu64 ymm7, ymmword ptr [rdi+9952]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+10464]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+10472]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+10480]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+10488]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4480]
vmovdqu64 ymm15, ymmword ptr [rdi+12000]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11008], ymm0
vmovdqu64 ymmword ptr [rdi+11040], ymm1
vmovdqu64 ymmword ptr [rdi+11072], ymm2
vmovdqu64 ymmword ptr [rdi+11104], ymm3
vmovdqu64 ymmword ptr [rdi+11136], ymm4
vmovdqu64 ymmword ptr [rdi+11168], ymm5
vmovdqu64 ymmword ptr [rdi+11200], ymm6
vmovdqu64 ymmword ptr [rdi+11232], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+10240]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9984]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9992]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+10000]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+10008]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4512]
vmovdqu64 ymm8, ymmword ptr [rdi+11776]
vmovdqu64 ymm1, ymmword ptr [rdi+10272]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10016]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+10024]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+10032]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+10040]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4544]
vmovdqu64 ymm9, ymmword ptr [rdi+11808]
vmovdqu64 ymm2, ymmword ptr [rdi+10304]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10048]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+10056]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+10064]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+10072]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4576]
vmovdqu64 ymm10, ymmword ptr [rdi+11840]
vmovdqu64 ymm3, ymmword ptr [rdi+10336]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10080]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+10088]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+10096]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+10104]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4608]
vmovdqu64 ymm11, ymmword ptr [rdi+11872]
vmovdqu64 ymm4, ymmword ptr [rdi+10368]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10112]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+10120]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+10128]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+10136]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4640]
vmovdqu64 ymm12, ymmword ptr [rdi+11904]
vmovdqu64 ymm5, ymmword ptr [rdi+10400]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10144]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+10152]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+10160]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+10168]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4672]
vmovdqu64 ymm13, ymmword ptr [rdi+11936]
vmovdqu64 ymm6, ymmword ptr [rdi+10432]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10176]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+10184]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+10192]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+10200]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4704]
vmovdqu64 ymm14, ymmword ptr [rdi+11968]
vmovdqu64 ymm7, ymmword ptr [rdi+10464]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10208]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+10216]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+10224]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+10232]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4736]
vmovdqu64 ymm15, ymmword ptr [rdi+12000]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9728], ymm0
vmovdqu64 ymmword ptr [rdi+9760], ymm1
vmovdqu64 ymmword ptr [rdi+9792], ymm2
vmovdqu64 ymmword ptr [rdi+9824], ymm3
vmovdqu64 ymmword ptr [rdi+9856], ymm4
vmovdqu64 ymmword ptr [rdi+9888], ymm5
vmovdqu64 ymmword ptr [rdi+9920], ymm6
vmovdqu64 ymmword ptr [rdi+9952], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+10496]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+7680]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+7688]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+7696]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+7704]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4256]
vmovdqu64 ymm8, ymmword ptr [rdi+9472]
vmovdqu64 ymm1, ymmword ptr [rdi+10528]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+7712]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+7720]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+7728]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+7736]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4288]
vmovdqu64 ymm9, ymmword ptr [rdi+9504]
vmovdqu64 ymm2, ymmword ptr [rdi+10560]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+7744]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+7752]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+7760]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+7768]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4320]
vmovdqu64 ymm10, ymmword ptr [rdi+9536]
vmovdqu64 ymm3, ymmword ptr [rdi+10592]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+7776]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+7784]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+7792]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+7800]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4352]
vmovdqu64 ymm11, ymmword ptr [rdi+9568]
vmovdqu64 ymm4, ymmword ptr [rdi+10624]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+7808]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+7816]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+7824]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+7832]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4384]
vmovdqu64 ymm12, ymmword ptr [rdi+9600]
vmovdqu64 ymm5, ymmword ptr [rdi+10656]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+7840]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+7848]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+7856]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+7864]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4416]
vmovdqu64 ymm13, ymmword ptr [rdi+9632]
vmovdqu64 ymm6, ymmword ptr [rdi+10688]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+7872]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+7880]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+7888]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+7896]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4448]
vmovdqu64 ymm14, ymmword ptr [rdi+9664]
vmovdqu64 ymm7, ymmword ptr [rdi+10720]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+7904]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+7912]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+7920]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+7928]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4480]
vmovdqu64 ymm15, ymmword ptr [rdi+9696]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9472], ymm0
vmovdqu64 ymmword ptr [rdi+9504], ymm1
vmovdqu64 ymmword ptr [rdi+9536], ymm2
vmovdqu64 ymmword ptr [rdi+9568], ymm3
vmovdqu64 ymmword ptr [rdi+9600], ymm4
vmovdqu64 ymmword ptr [rdi+9632], ymm5
vmovdqu64 ymmword ptr [rdi+9664], ymm6
vmovdqu64 ymmword ptr [rdi+9696], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+9472]
vmovdqu64 ymm1, ymmword ptr [rdi+9504]
vmovdqu64 ymm2, ymmword ptr [rdi+9536]
vmovdqu64 ymm3, ymmword ptr [rdi+9568]
vmovdqu64 ymm4, ymmword ptr [rdi+9600]
vmovdqu64 ymm5, ymmword ptr [rdi+9632]
vmovdqu64 ymm6, ymmword ptr [rdi+9664]
vmovdqu64 ymm7, ymmword ptr [rdi+9696]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+9984], ymm0
vmovdqu64 ymmword ptr [rdi+10016], ymm1
vmovdqu64 ymmword ptr [rdi+10048], ymm2
vmovdqu64 ymmword ptr [rdi+10080], ymm3
vmovdqu64 ymmword ptr [rdi+10112], ymm4
vmovdqu64 ymmword ptr [rdi+10144], ymm5
vmovdqu64 ymmword ptr [rdi+10176], ymm6
vmovdqu64 ymmword ptr [rdi+10208], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+9984]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+12032]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+12032]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+11008]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+12040]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+12040]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+11016]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+12048]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+12048]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+11024]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+12056]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+12056]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+11032]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4512]
vmovdqu64 ymm8, ymmword ptr [rdi+9472]
vmovdqu64 ymm1, ymmword ptr [rdi+10016]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+12064]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+12064]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+11040]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+12072]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+12072]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+11048]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+12080]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+12080]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+11056]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+12088]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+12088]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+11064]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4544]
vmovdqu64 ymm9, ymmword ptr [rdi+9504]
vmovdqu64 ymm2, ymmword ptr [rdi+10048]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+12096]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+12096]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+11072]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+12104]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+12104]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+11080]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+12112]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+12112]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+11088]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+12120]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+12120]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+11096]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4576]
vmovdqu64 ymm10, ymmword ptr [rdi+9536]
vmovdqu64 ymm3, ymmword ptr [rdi+10080]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+12128]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+12128]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+11104]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+12136]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+12136]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+11112]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+12144]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+12144]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+11120]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+12152]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+12152]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+11128]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4608]
vmovdqu64 ymm11, ymmword ptr [rdi+9568]
vmovdqu64 ymm4, ymmword ptr [rdi+10112]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+12160]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+12160]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+11136]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+12168]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+12168]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+11144]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+12176]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+12176]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+11152]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+12184]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+12184]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+11160]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4640]
vmovdqu64 ymm12, ymmword ptr [rdi+9600]
vmovdqu64 ymm5, ymmword ptr [rdi+10144]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+12192]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+12192]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+11168]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+12200]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+12200]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+11176]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+12208]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+12208]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+11184]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+12216]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+12216]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+11192]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4672]
vmovdqu64 ymm13, ymmword ptr [rdi+9632]
vmovdqu64 ymm6, ymmword ptr [rdi+10176]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+12224]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+12224]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+11200]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+12232]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+12232]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+11208]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+12240]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+12240]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+11216]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+12248]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+12248]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+11224]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4704]
vmovdqu64 ymm14, ymmword ptr [rdi+9664]
vmovdqu64 ymm7, ymmword ptr [rdi+10208]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+12256]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+12256]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+11232]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+12264]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+12264]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+11240]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+12272]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+12272]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+11248]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+12280]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+12280]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+11256]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4736]
vmovdqu64 ymm15, ymmword ptr [rdi+9696]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9472], ymm0
vmovdqu64 ymmword ptr [rdi+9504], ymm1
vmovdqu64 ymmword ptr [rdi+9536], ymm2
vmovdqu64 ymmword ptr [rdi+9568], ymm3
vmovdqu64 ymmword ptr [rdi+9600], ymm4
vmovdqu64 ymmword ptr [rdi+9632], ymm5
vmovdqu64 ymmword ptr [rdi+9664], ymm6
vmovdqu64 ymmword ptr [rdi+9696], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7936]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+10496]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+10504]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+10512]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+10520]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4256]
vmovdqu64 ymm8, ymmword ptr [rdi+11264]
vmovdqu64 ymm1, ymmword ptr [rdi+7968]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+10528]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+10536]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+10544]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+10552]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4288]
vmovdqu64 ymm9, ymmword ptr [rdi+11296]
vmovdqu64 ymm2, ymmword ptr [rdi+8000]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+10560]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+10568]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+10576]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+10584]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4320]
vmovdqu64 ymm10, ymmword ptr [rdi+11328]
vmovdqu64 ymm3, ymmword ptr [rdi+8032]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+10592]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+10600]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+10608]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+10616]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4352]
vmovdqu64 ymm11, ymmword ptr [rdi+11360]
vmovdqu64 ymm4, ymmword ptr [rdi+8064]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+10624]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+10632]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+10640]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+10648]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4384]
vmovdqu64 ymm12, ymmword ptr [rdi+11392]
vmovdqu64 ymm5, ymmword ptr [rdi+8096]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+10656]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+10664]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+10672]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+10680]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4416]
vmovdqu64 ymm13, ymmword ptr [rdi+11424]
vmovdqu64 ymm6, ymmword ptr [rdi+8128]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+10688]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+10696]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+10704]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+10712]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4448]
vmovdqu64 ymm14, ymmword ptr [rdi+11456]
vmovdqu64 ymm7, ymmword ptr [rdi+8160]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+10720]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+10728]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+10736]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+10744]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4480]
vmovdqu64 ymm15, ymmword ptr [rdi+11488]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+10240], ymm0
vmovdqu64 ymmword ptr [rdi+10272], ymm1
vmovdqu64 ymmword ptr [rdi+10304], ymm2
vmovdqu64 ymmword ptr [rdi+10336], ymm3
vmovdqu64 ymmword ptr [rdi+10368], ymm4
vmovdqu64 ymmword ptr [rdi+10400], ymm5
vmovdqu64 ymmword ptr [rdi+10432], ymm6
vmovdqu64 ymmword ptr [rdi+10464], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+10240]
vmovdqu64 ymm1, ymmword ptr [rdi+10272]
vmovdqu64 ymm2, ymmword ptr [rdi+10304]
vmovdqu64 ymm3, ymmword ptr [rdi+10336]
vmovdqu64 ymm4, ymmword ptr [rdi+10368]
vmovdqu64 ymm5, ymmword ptr [rdi+10400]
vmovdqu64 ymm6, ymmword ptr [rdi+10432]
vmovdqu64 ymm7, ymmword ptr [rdi+10464]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+10496], ymm0
vmovdqu64 ymmword ptr [rdi+10528], ymm1
vmovdqu64 ymmword ptr [rdi+10560], ymm2
vmovdqu64 ymmword ptr [rdi+10592], ymm3
vmovdqu64 ymmword ptr [rdi+10624], ymm4
vmovdqu64 ymmword ptr [rdi+10656], ymm5
vmovdqu64 ymmword ptr [rdi+10688], ymm6
vmovdqu64 ymmword ptr [rdi+10720], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+10496]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+11008]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+11016]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+11024]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+11032]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4512]
vmovdqu64 ymm8, ymmword ptr [rdi+10240]
vmovdqu64 ymm1, ymmword ptr [rdi+10528]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+11040]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+11048]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+11056]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+11064]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4544]
vmovdqu64 ymm9, ymmword ptr [rdi+10272]
vmovdqu64 ymm2, ymmword ptr [rdi+10560]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+11072]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+11080]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+11088]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+11096]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4576]
vmovdqu64 ymm10, ymmword ptr [rdi+10304]
vmovdqu64 ymm3, ymmword ptr [rdi+10592]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+11104]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+11112]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+11120]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+11128]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4608]
vmovdqu64 ymm11, ymmword ptr [rdi+10336]
vmovdqu64 ymm4, ymmword ptr [rdi+10624]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+11136]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+11144]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+11152]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+11160]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4640]
vmovdqu64 ymm12, ymmword ptr [rdi+10368]
vmovdqu64 ymm5, ymmword ptr [rdi+10656]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+11168]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+11176]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+11184]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+11192]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4672]
vmovdqu64 ymm13, ymmword ptr [rdi+10400]
vmovdqu64 ymm6, ymmword ptr [rdi+10688]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+11200]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+11208]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+11216]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+11224]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4704]
vmovdqu64 ymm14, ymmword ptr [rdi+10432]
vmovdqu64 ymm7, ymmword ptr [rdi+10720]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+11232]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+11240]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+11248]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+11256]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4736]
vmovdqu64 ymm15, ymmword ptr [rdi+10464]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+10240], ymm0
vmovdqu64 ymmword ptr [rdi+10272], ymm1
vmovdqu64 ymmword ptr [rdi+10304], ymm2
vmovdqu64 ymmword ptr [rdi+10336], ymm3
vmovdqu64 ymmword ptr [rdi+10368], ymm4
vmovdqu64 ymmword ptr [rdi+10400], ymm5
vmovdqu64 ymmword ptr [rdi+10432], ymm6
vmovdqu64 ymmword ptr [rdi+10464], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+10752]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+7680]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+7688]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+7696]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+7704]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4256]
vmovdqu64 ymm8, ymmword ptr [rdi+11520]
vmovdqu64 ymm1, ymmword ptr [rdi+10784]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+7712]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+7720]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+7728]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+7736]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4288]
vmovdqu64 ymm9, ymmword ptr [rdi+11552]
vmovdqu64 ymm2, ymmword ptr [rdi+10816]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+7744]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+7752]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+7760]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+7768]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4320]
vmovdqu64 ymm10, ymmword ptr [rdi+11584]
vmovdqu64 ymm3, ymmword ptr [rdi+10848]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+7776]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+7784]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+7792]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+7800]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4352]
vmovdqu64 ymm11, ymmword ptr [rdi+11616]
vmovdqu64 ymm4, ymmword ptr [rdi+10880]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+7808]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+7816]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+7824]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+7832]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4384]
vmovdqu64 ymm12, ymmword ptr [rdi+11648]
vmovdqu64 ymm5, ymmword ptr [rdi+10912]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+7840]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+7848]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+7856]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+7864]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4416]
vmovdqu64 ymm13, ymmword ptr [rdi+11680]
vmovdqu64 ymm6, ymmword ptr [rdi+10944]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+7872]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+7880]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+7888]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+7896]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4448]
vmovdqu64 ymm14, ymmword ptr [rdi+11712]
vmovdqu64 ymm7, ymmword ptr [rdi+10976]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+7904]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+7912]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+7920]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+7928]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4480]
vmovdqu64 ymm15, ymmword ptr [rdi+11744]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11264], ymm0
vmovdqu64 ymmword ptr [rdi+11296], ymm1
vmovdqu64 ymmword ptr [rdi+11328], ymm2
vmovdqu64 ymmword ptr [rdi+11360], ymm3
vmovdqu64 ymmword ptr [rdi+11392], ymm4
vmovdqu64 ymmword ptr [rdi+11424], ymm5
vmovdqu64 ymmword ptr [rdi+11456], ymm6
vmovdqu64 ymmword ptr [rdi+11488], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11264]
vmovdqu64 ymm1, ymmword ptr [rdi+11296]
vmovdqu64 ymm2, ymmword ptr [rdi+11328]
vmovdqu64 ymm3, ymmword ptr [rdi+11360]
vmovdqu64 ymm4, ymmword ptr [rdi+11392]
vmovdqu64 ymm5, ymmword ptr [rdi+11424]
vmovdqu64 ymm6, ymmword ptr [rdi+11456]
vmovdqu64 ymm7, ymmword ptr [rdi+11488]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+11776], ymm0
vmovdqu64 ymmword ptr [rdi+11808], ymm1
vmovdqu64 ymmword ptr [rdi+11840], ymm2
vmovdqu64 ymmword ptr [rdi+11872], ymm3
vmovdqu64 ymmword ptr [rdi+11904], ymm4
vmovdqu64 ymmword ptr [rdi+11936], ymm5
vmovdqu64 ymmword ptr [rdi+11968], ymm6
vmovdqu64 ymmword ptr [rdi+12000], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11776]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+12032]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+12032]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+12040]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+12040]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+12048]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+12048]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+12056]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+12056]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4512]
vmovdqu64 ymm8, ymmword ptr [rdi+11264]
vmovdqu64 ymm1, ymmword ptr [rdi+11808]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+12064]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+12064]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+12072]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+12072]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+12080]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+12080]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+12088]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+12088]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4544]
vmovdqu64 ymm9, ymmword ptr [rdi+11296]
vmovdqu64 ymm2, ymmword ptr [rdi+11840]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+12096]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+12096]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+12104]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+12104]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+12112]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+12112]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+12120]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+12120]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4576]
vmovdqu64 ymm10, ymmword ptr [rdi+11328]
vmovdqu64 ymm3, ymmword ptr [rdi+11872]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+12128]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+12128]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+12136]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+12136]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+12144]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+12144]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+12152]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+12152]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4608]
vmovdqu64 ymm11, ymmword ptr [rdi+11360]
vmovdqu64 ymm4, ymmword ptr [rdi+11904]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+12160]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+12160]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+12168]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+12168]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+12176]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+12176]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+12184]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+12184]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4640]
vmovdqu64 ymm12, ymmword ptr [rdi+11392]
vmovdqu64 ymm5, ymmword ptr [rdi+11936]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+12192]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+12192]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+12200]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+12200]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+12208]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+12208]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+12216]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+12216]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4672]
vmovdqu64 ymm13, ymmword ptr [rdi+11424]
vmovdqu64 ymm6, ymmword ptr [rdi+11968]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+12224]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+12224]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+12232]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+12232]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+12240]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+12240]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+12248]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+12248]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4704]
vmovdqu64 ymm14, ymmword ptr [rdi+11456]
vmovdqu64 ymm7, ymmword ptr [rdi+12000]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+12256]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+12256]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+12264]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+12264]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+12272]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+12272]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+12280]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+12280]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4736]
vmovdqu64 ymm15, ymmword ptr [rdi+11488]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+11264], ymm0
vmovdqu64 ymmword ptr [rdi+11296], ymm1
vmovdqu64 ymmword ptr [rdi+11328], ymm2
vmovdqu64 ymmword ptr [rdi+11360], ymm3
vmovdqu64 ymmword ptr [rdi+11392], ymm4
vmovdqu64 ymmword ptr [rdi+11424], ymm5
vmovdqu64 ymmword ptr [rdi+11456], ymm6
vmovdqu64 ymmword ptr [rdi+11488], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+10752]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+7680]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+7688]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+7696]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+7704]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+11520]
vmovdqu64 ymm1, ymmword ptr [rdi+10784]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+7712]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+7720]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+7728]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+7736]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+11552]
vmovdqu64 ymm2, ymmword ptr [rdi+10816]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+7744]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+7752]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+7760]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+7768]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+11584]
vmovdqu64 ymm3, ymmword ptr [rdi+10848]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+7776]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+7784]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+7792]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+7800]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+11616]
vmovdqu64 ymm4, ymmword ptr [rdi+10880]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+7808]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+7816]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+7824]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+7832]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+11648]
vmovdqu64 ymm5, ymmword ptr [rdi+10912]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+7840]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+7848]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+7856]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+7864]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+11680]
vmovdqu64 ymm6, ymmword ptr [rdi+10944]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+7872]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+7880]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+7888]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+7896]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+11712]
vmovdqu64 ymm7, ymmword ptr [rdi+10976]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+7904]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+7912]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+7920]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+7928]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+11744]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7680], ymm0
vmovdqu64 ymmword ptr [rdi+7712], ymm1
vmovdqu64 ymmword ptr [rdi+7744], ymm2
vmovdqu64 ymmword ptr [rdi+7776], ymm3
vmovdqu64 ymmword ptr [rdi+7808], ymm4
vmovdqu64 ymmword ptr [rdi+7840], ymm5
vmovdqu64 ymmword ptr [rdi+7872], ymm6
vmovdqu64 ymmword ptr [rdi+7904], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7680]
vmovdqu64 ymm1, ymmword ptr [rdi+7712]
vmovdqu64 ymm2, ymmword ptr [rdi+7744]
vmovdqu64 ymm3, ymmword ptr [rdi+7776]
vmovdqu64 ymm4, ymmword ptr [rdi+7808]
vmovdqu64 ymm5, ymmword ptr [rdi+7840]
vmovdqu64 ymm6, ymmword ptr [rdi+7872]
vmovdqu64 ymm7, ymmword ptr [rdi+7904]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+11520], ymm0
vmovdqu64 ymmword ptr [rdi+11552], ymm1
vmovdqu64 ymmword ptr [rdi+11584], ymm2
vmovdqu64 ymmword ptr [rdi+11616], ymm3
vmovdqu64 ymmword ptr [rdi+11648], ymm4
vmovdqu64 ymmword ptr [rdi+11680], ymm5
vmovdqu64 ymmword ptr [rdi+11712], ymm6
vmovdqu64 ymmword ptr [rdi+11744], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11520]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+12032]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+12032]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+12040]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+12040]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+12048]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+12048]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+12056]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+12056]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4512]
vmovdqu64 ymm8, ymmword ptr [rdi+7680]
vmovdqu64 ymm1, ymmword ptr [rdi+11552]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+12064]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+12064]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+12072]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+12072]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+12080]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+12080]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+12088]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+12088]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4544]
vmovdqu64 ymm9, ymmword ptr [rdi+7712]
vmovdqu64 ymm2, ymmword ptr [rdi+11584]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+12096]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+12096]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+12104]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+12104]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+12112]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+12112]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+12120]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+12120]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4576]
vmovdqu64 ymm10, ymmword ptr [rdi+7744]
vmovdqu64 ymm3, ymmword ptr [rdi+11616]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+12128]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+12128]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+12136]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+12136]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+12144]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+12144]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+12152]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+12152]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4608]
vmovdqu64 ymm11, ymmword ptr [rdi+7776]
vmovdqu64 ymm4, ymmword ptr [rdi+11648]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+12160]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+12160]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+12168]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+12168]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+12176]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+12176]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+12184]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+12184]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4640]
vmovdqu64 ymm12, ymmword ptr [rdi+7808]
vmovdqu64 ymm5, ymmword ptr [rdi+11680]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+12192]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+12192]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+12200]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+12200]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+12208]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+12208]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+12216]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+12216]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4672]
vmovdqu64 ymm13, ymmword ptr [rdi+7840]
vmovdqu64 ymm6, ymmword ptr [rdi+11712]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+12224]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+12224]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+12232]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+12232]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+12240]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+12240]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+12248]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+12248]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4704]
vmovdqu64 ymm14, ymmword ptr [rdi+7872]
vmovdqu64 ymm7, ymmword ptr [rdi+11744]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+12256]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+12256]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+12264]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+12264]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+12272]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+12272]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+12280]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+12280]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4736]
vmovdqu64 ymm15, ymmword ptr [rdi+7904]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7680], ymm0
vmovdqu64 ymmword ptr [rdi+7712], ymm1
vmovdqu64 ymmword ptr [rdi+7744], ymm2
vmovdqu64 ymmword ptr [rdi+7776], ymm3
vmovdqu64 ymmword ptr [rdi+7808], ymm4
vmovdqu64 ymmword ptr [rdi+7840], ymm5
vmovdqu64 ymmword ptr [rdi+7872], ymm6
vmovdqu64 ymmword ptr [rdi+7904], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+10752]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+7936]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+7944]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+7952]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+7960]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4256]
vmovdqu64 ymm8, ymmword ptr [rdi+8192]
vmovdqu64 ymm1, ymmword ptr [rdi+10784]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+7968]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+7976]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+7984]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+7992]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4288]
vmovdqu64 ymm9, ymmword ptr [rdi+8224]
vmovdqu64 ymm2, ymmword ptr [rdi+10816]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8000]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8008]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8016]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8024]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4320]
vmovdqu64 ymm10, ymmword ptr [rdi+8256]
vmovdqu64 ymm3, ymmword ptr [rdi+10848]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8032]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8040]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8048]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8056]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4352]
vmovdqu64 ymm11, ymmword ptr [rdi+8288]
vmovdqu64 ymm4, ymmword ptr [rdi+10880]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8064]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8072]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8080]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8088]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4384]
vmovdqu64 ymm12, ymmword ptr [rdi+8320]
vmovdqu64 ymm5, ymmword ptr [rdi+10912]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8096]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8104]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8112]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8120]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4416]
vmovdqu64 ymm13, ymmword ptr [rdi+8352]
vmovdqu64 ymm6, ymmword ptr [rdi+10944]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8128]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8136]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8144]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8152]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4448]
vmovdqu64 ymm14, ymmword ptr [rdi+8384]
vmovdqu64 ymm7, ymmword ptr [rdi+10976]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8160]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8168]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8176]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8184]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4480]
vmovdqu64 ymm15, ymmword ptr [rdi+8416]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+12288], ymm0
vmovdqu64 ymmword ptr [rdi+12320], ymm1
vmovdqu64 ymmword ptr [rdi+12352], ymm2
vmovdqu64 ymmword ptr [rdi+12384], ymm3
vmovdqu64 ymmword ptr [rdi+12416], ymm4
vmovdqu64 ymmword ptr [rdi+12448], ymm5
vmovdqu64 ymmword ptr [rdi+12480], ymm6
vmovdqu64 ymmword ptr [rdi+12512], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+12288]
vmovdqu64 ymm1, ymmword ptr [rdi+12320]
vmovdqu64 ymm2, ymmword ptr [rdi+12352]
vmovdqu64 ymm3, ymmword ptr [rdi+12384]
vmovdqu64 ymm4, ymmword ptr [rdi+12416]
vmovdqu64 ymm5, ymmword ptr [rdi+12448]
vmovdqu64 ymm6, ymmword ptr [rdi+12480]
vmovdqu64 ymm7, ymmword ptr [rdi+12512]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+12544], ymm0
vmovdqu64 ymmword ptr [rdi+12576], ymm1
vmovdqu64 ymmword ptr [rdi+12608], ymm2
vmovdqu64 ymmword ptr [rdi+12640], ymm3
vmovdqu64 ymmword ptr [rdi+12672], ymm4
vmovdqu64 ymmword ptr [rdi+12704], ymm5
vmovdqu64 ymmword ptr [rdi+12736], ymm6
vmovdqu64 ymmword ptr [rdi+12768], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+12544]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4512]
vmovdqu64 ymm8, ymmword ptr [rdi+12288]
vmovdqu64 ymm1, ymmword ptr [rdi+12576]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4544]
vmovdqu64 ymm9, ymmword ptr [rdi+12320]
vmovdqu64 ymm2, ymmword ptr [rdi+12608]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4576]
vmovdqu64 ymm10, ymmword ptr [rdi+12352]
vmovdqu64 ymm3, ymmword ptr [rdi+12640]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4608]
vmovdqu64 ymm11, ymmword ptr [rdi+12384]
vmovdqu64 ymm4, ymmword ptr [rdi+12672]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4640]
vmovdqu64 ymm12, ymmword ptr [rdi+12416]
vmovdqu64 ymm5, ymmword ptr [rdi+12704]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4672]
vmovdqu64 ymm13, ymmword ptr [rdi+12448]
vmovdqu64 ymm6, ymmword ptr [rdi+12736]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4704]
vmovdqu64 ymm14, ymmword ptr [rdi+12480]
vmovdqu64 ymm7, ymmword ptr [rdi+12768]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4736]
vmovdqu64 ymm15, ymmword ptr [rdi+12512]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+12288], ymm0
vmovdqu64 ymmword ptr [rdi+12320], ymm1
vmovdqu64 ymmword ptr [rdi+12352], ymm2
vmovdqu64 ymmword ptr [rdi+12384], ymm3
vmovdqu64 ymmword ptr [rdi+12416], ymm4
vmovdqu64 ymmword ptr [rdi+12448], ymm5
vmovdqu64 ymmword ptr [rdi+12480], ymm6
vmovdqu64 ymmword ptr [rdi+12512], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+10752]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+7936]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+7944]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+7952]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+7960]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+8192]
vmovdqu64 ymm1, ymmword ptr [rdi+10784]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+7968]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+7976]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+7984]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+7992]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+8224]
vmovdqu64 ymm2, ymmword ptr [rdi+10816]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8000]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8008]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8016]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8024]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+8256]
vmovdqu64 ymm3, ymmword ptr [rdi+10848]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8032]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8040]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8048]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8056]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+8288]
vmovdqu64 ymm4, ymmword ptr [rdi+10880]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8064]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8072]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8080]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8088]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+8320]
vmovdqu64 ymm5, ymmword ptr [rdi+10912]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8096]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8104]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8112]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8120]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+8352]
vmovdqu64 ymm6, ymmword ptr [rdi+10944]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8128]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8136]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8144]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8152]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+8384]
vmovdqu64 ymm7, ymmword ptr [rdi+10976]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8160]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8168]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8176]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8184]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+8416]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7936], ymm0
vmovdqu64 ymmword ptr [rdi+7968], ymm1
vmovdqu64 ymmword ptr [rdi+8000], ymm2
vmovdqu64 ymmword ptr [rdi+8032], ymm3
vmovdqu64 ymmword ptr [rdi+8064], ymm4
vmovdqu64 ymmword ptr [rdi+8096], ymm5
vmovdqu64 ymmword ptr [rdi+8128], ymm6
vmovdqu64 ymmword ptr [rdi+8160], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7936]
vmovdqu64 ymm1, ymmword ptr [rdi+7968]
vmovdqu64 ymm2, ymmword ptr [rdi+8000]
vmovdqu64 ymm3, ymmword ptr [rdi+8032]
vmovdqu64 ymm4, ymmword ptr [rdi+8064]
vmovdqu64 ymm5, ymmword ptr [rdi+8096]
vmovdqu64 ymm6, ymmword ptr [rdi+8128]
vmovdqu64 ymm7, ymmword ptr [rdi+8160]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+8192], ymm0
vmovdqu64 ymmword ptr [rdi+8224], ymm1
vmovdqu64 ymmword ptr [rdi+8256], ymm2
vmovdqu64 ymmword ptr [rdi+8288], ymm3
vmovdqu64 ymmword ptr [rdi+8320], ymm4
vmovdqu64 ymmword ptr [rdi+8352], ymm5
vmovdqu64 ymmword ptr [rdi+8384], ymm6
vmovdqu64 ymmword ptr [rdi+8416], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8192]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4512]
vmovdqu64 ymm8, ymmword ptr [rdi+7936]
vmovdqu64 ymm1, ymmword ptr [rdi+8224]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4544]
vmovdqu64 ymm9, ymmword ptr [rdi+7968]
vmovdqu64 ymm2, ymmword ptr [rdi+8256]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4576]
vmovdqu64 ymm10, ymmword ptr [rdi+8000]
vmovdqu64 ymm3, ymmword ptr [rdi+8288]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4608]
vmovdqu64 ymm11, ymmword ptr [rdi+8032]
vmovdqu64 ymm4, ymmword ptr [rdi+8320]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4640]
vmovdqu64 ymm12, ymmword ptr [rdi+8064]
vmovdqu64 ymm5, ymmword ptr [rdi+8352]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4672]
vmovdqu64 ymm13, ymmword ptr [rdi+8096]
vmovdqu64 ymm6, ymmword ptr [rdi+8384]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4704]
vmovdqu64 ymm14, ymmword ptr [rdi+8128]
vmovdqu64 ymm7, ymmword ptr [rdi+8416]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4736]
vmovdqu64 ymm15, ymmword ptr [rdi+8160]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+7936], ymm0
vmovdqu64 ymmword ptr [rdi+7968], ymm1
vmovdqu64 ymmword ptr [rdi+8000], ymm2
vmovdqu64 ymmword ptr [rdi+8032], ymm3
vmovdqu64 ymmword ptr [rdi+8064], ymm4
vmovdqu64 ymmword ptr [rdi+8096], ymm5
vmovdqu64 ymmword ptr [rdi+8128], ymm6
vmovdqu64 ymmword ptr [rdi+8160], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+12032]
vmovdqu64 ymm1, ymmword ptr [rdi+12064]
vmovdqu64 ymm2, ymmword ptr [rdi+12096]
vmovdqu64 ymm3, ymmword ptr [rdi+12128]
vmovdqu64 ymm4, ymmword ptr [rdi+12160]
vmovdqu64 ymm5, ymmword ptr [rdi+12192]
vmovdqu64 ymm6, ymmword ptr [rdi+12224]
vmovdqu64 ymm7, ymmword ptr [rdi+12256]
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+10752], ymm0
vmovdqu64 ymmword ptr [rdi+10784], ymm1
vmovdqu64 ymmword ptr [rdi+10816], ymm2
vmovdqu64 ymmword ptr [rdi+10848], ymm3
vmovdqu64 ymmword ptr [rdi+10880], ymm4
vmovdqu64 ymmword ptr [rdi+10912], ymm5
vmovdqu64 ymmword ptr [rdi+10944], ymm6
vmovdqu64 ymmword ptr [rdi+10976], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8448]
vmovdqu64 ymm1, ymmword ptr [rdi+8480]
vmovdqu64 ymm2, ymmword ptr [rdi+8512]
vmovdqu64 ymm3, ymmword ptr [rdi+8544]
vmovdqu64 ymm4, ymmword ptr [rdi+8576]
vmovdqu64 ymm5, ymmword ptr [rdi+8608]
vmovdqu64 ymm6, ymmword ptr [rdi+8640]
vmovdqu64 ymm7, ymmword ptr [rdi+8672]
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+12800], ymm0
vmovdqu64 ymmword ptr [rdi+12832], ymm1
vmovdqu64 ymmword ptr [rdi+12864], ymm2
vmovdqu64 ymmword ptr [rdi+12896], ymm3
vmovdqu64 ymmword ptr [rdi+12928], ymm4
vmovdqu64 ymmword ptr [rdi+12960], ymm5
vmovdqu64 ymmword ptr [rdi+12992], ymm6
vmovdqu64 ymmword ptr [rdi+13024], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+9984]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+12032]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+11008]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+12040]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+11016]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+12048]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+11024]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+12056]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+11032]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+10016]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+12064]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+11040]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+12072]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+11048]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+12080]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+11056]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+12088]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+11064]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+10048]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+12096]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+11072]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+12104]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+11080]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+12112]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+11088]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+12120]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+11096]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+10080]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+12128]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+11104]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+12136]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+11112]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+12144]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+11120]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+12152]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+11128]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+10112]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+12160]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+11136]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+12168]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+11144]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+12176]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+11152]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+12184]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+11160]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+10144]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+12192]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+11168]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+12200]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+11176]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+12208]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+11184]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+12216]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+11192]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+10176]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+12224]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+11200]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+12232]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+11208]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+12240]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+11216]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+12248]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+11224]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+10208]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+12256]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+11232]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+12264]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+11240]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+12272]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+11248]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+12280]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+11256]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+9984], ymm0
vmovdqu64 ymmword ptr [rdi+10016], ymm1
vmovdqu64 ymmword ptr [rdi+10048], ymm2
vmovdqu64 ymmword ptr [rdi+10080], ymm3
vmovdqu64 ymmword ptr [rdi+10112], ymm4
vmovdqu64 ymmword ptr [rdi+10144], ymm5
vmovdqu64 ymmword ptr [rdi+10176], ymm6
vmovdqu64 ymmword ptr [rdi+10208], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+10496]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+11008]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+11016]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+11024]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+11032]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+10528]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+11040]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+11048]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+11056]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+11064]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+10560]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+11072]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+11080]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+11088]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+11096]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+10592]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+11104]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+11112]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+11120]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+11128]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+10624]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+11136]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+11144]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+11152]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+11160]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+10656]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+11168]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+11176]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+11184]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+11192]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+10688]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+11200]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+11208]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+11216]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+11224]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+10720]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+11232]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+11240]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+11248]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+11256]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+10496], ymm0
vmovdqu64 ymmword ptr [rdi+10528], ymm1
vmovdqu64 ymmword ptr [rdi+10560], ymm2
vmovdqu64 ymmword ptr [rdi+10592], ymm3
vmovdqu64 ymmword ptr [rdi+10624], ymm4
vmovdqu64 ymmword ptr [rdi+10656], ymm5
vmovdqu64 ymmword ptr [rdi+10688], ymm6
vmovdqu64 ymmword ptr [rdi+10720], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8192]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+8224]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+8256]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+8288]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+8320]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+8352]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+8384]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+8416]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+8192], ymm0
vmovdqu64 ymmword ptr [rdi+8224], ymm1
vmovdqu64 ymmword ptr [rdi+8256], ymm2
vmovdqu64 ymmword ptr [rdi+8288], ymm3
vmovdqu64 ymmword ptr [rdi+8320], ymm4
vmovdqu64 ymmword ptr [rdi+8352], ymm5
vmovdqu64 ymmword ptr [rdi+8384], ymm6
vmovdqu64 ymmword ptr [rdi+8416], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11520]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+12032]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+12040]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+12048]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+12056]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+11552]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+12064]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+12072]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+12080]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+12088]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+11584]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+12096]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+12104]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+12112]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+12120]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+11616]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+12128]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+12136]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+12144]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+12152]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+11648]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+12160]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+12168]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+12176]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+12184]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+11680]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+12192]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+12200]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+12208]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+12216]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+11712]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+12224]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+12232]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+12240]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+12248]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+11744]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+12256]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+12264]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+12272]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+12280]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11008], ymm0
vmovdqu64 ymmword ptr [rdi+11040], ymm1
vmovdqu64 ymmword ptr [rdi+11072], ymm2
vmovdqu64 ymmword ptr [rdi+11104], ymm3
vmovdqu64 ymmword ptr [rdi+11136], ymm4
vmovdqu64 ymmword ptr [rdi+11168], ymm5
vmovdqu64 ymmword ptr [rdi+11200], ymm6
vmovdqu64 ymmword ptr [rdi+11232], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11776]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+12032]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+12040]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+12048]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+12056]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+11808]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+12064]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+12072]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+12080]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+12088]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+11840]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+12096]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+12104]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+12112]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+12120]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+11872]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+12128]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+12136]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+12144]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+12152]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+11904]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+12160]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+12168]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+12176]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+12184]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+11936]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+12192]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+12200]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+12208]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+12216]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+11968]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+12224]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+12232]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+12240]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+12248]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+12000]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+12256]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+12264]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+12272]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+12280]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11520], ymm0
vmovdqu64 ymmword ptr [rdi+11552], ymm1
vmovdqu64 ymmword ptr [rdi+11584], ymm2
vmovdqu64 ymmword ptr [rdi+11616], ymm3
vmovdqu64 ymmword ptr [rdi+11648], ymm4
vmovdqu64 ymmword ptr [rdi+11680], ymm5
vmovdqu64 ymmword ptr [rdi+11712], ymm6
vmovdqu64 ymmword ptr [rdi+11744], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+12544]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8448]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+9728]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8456]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+9736]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8464]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+9744]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8472]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+9752]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+12576]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8480]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+9760]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8488]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9768]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8496]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9776]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8504]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9784]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+12608]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8512]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9792]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8520]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9800]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8528]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9808]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8536]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9816]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+12640]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8544]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9824]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8552]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9832]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8560]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9840]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8568]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9848]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+12672]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8576]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9856]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8584]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9864]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8592]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9872]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8600]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9880]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+12704]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8608]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9888]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8616]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9896]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8624]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9904]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8632]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9912]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+12736]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8640]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9920]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8648]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9928]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8656]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9936]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8664]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9944]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+12768]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8672]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9952]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8680]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9960]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8688]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9968]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8696]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9976]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+8448], ymm0
vmovdqu64 ymmword ptr [rdi+8480], ymm1
vmovdqu64 ymmword ptr [rdi+8512], ymm2
vmovdqu64 ymmword ptr [rdi+8544], ymm3
vmovdqu64 ymmword ptr [rdi+8576], ymm4
vmovdqu64 ymmword ptr [rdi+8608], ymm5
vmovdqu64 ymmword ptr [rdi+8640], ymm6
vmovdqu64 ymmword ptr [rdi+8672], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8704]
vmovdqu64 ymm1, ymmword ptr [rdi+8736]
vmovdqu64 ymm2, ymmword ptr [rdi+8768]
vmovdqu64 ymm3, ymmword ptr [rdi+8800]
vmovdqu64 ymm4, ymmword ptr [rdi+8832]
vmovdqu64 ymm5, ymmword ptr [rdi+8864]
vmovdqu64 ymm6, ymmword ptr [rdi+8896]
vmovdqu64 ymm7, ymmword ptr [rdi+8928]
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+9728], ymm0
vmovdqu64 ymmword ptr [rdi+9760], ymm1
vmovdqu64 ymmword ptr [rdi+9792], ymm2
vmovdqu64 ymmword ptr [rdi+9824], ymm3
vmovdqu64 ymmword ptr [rdi+9856], ymm4
vmovdqu64 ymmword ptr [rdi+9888], ymm5
vmovdqu64 ymmword ptr [rdi+9920], ymm6
vmovdqu64 ymmword ptr [rdi+9952], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+8960]
vmovdqu64 ymm1, ymmword ptr [rdi+8992]
vmovdqu64 ymm2, ymmword ptr [rdi+9024]
vmovdqu64 ymm3, ymmword ptr [rdi+9056]
vmovdqu64 ymm4, ymmword ptr [rdi+9088]
vmovdqu64 ymm5, ymmword ptr [rdi+9120]
vmovdqu64 ymm6, ymmword ptr [rdi+9152]
vmovdqu64 ymm7, ymmword ptr [rdi+9184]
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+11776], ymm0
vmovdqu64 ymmword ptr [rdi+11808], ymm1
vmovdqu64 ymmword ptr [rdi+11840], ymm2
vmovdqu64 ymmword ptr [rdi+11872], ymm3
vmovdqu64 ymmword ptr [rdi+11904], ymm4
vmovdqu64 ymmword ptr [rdi+11936], ymm5
vmovdqu64 ymmword ptr [rdi+11968], ymm6
vmovdqu64 ymmword ptr [rdi+12000], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+9472]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+9504]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+9536]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+9568]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+9600]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+9632]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+9664]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+9696]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8936]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8944]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8952]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+9472], ymm0
vmovdqu64 ymmword ptr [rdi+9504], ymm1
vmovdqu64 ymmword ptr [rdi+9536], ymm2
vmovdqu64 ymmword ptr [rdi+9568], ymm3
vmovdqu64 ymmword ptr [rdi+9600], ymm4
vmovdqu64 ymmword ptr [rdi+9632], ymm5
vmovdqu64 ymmword ptr [rdi+9664], ymm6
vmovdqu64 ymmword ptr [rdi+9696], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+10240]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8960]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8968]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8976]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8984]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+10272]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8992]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9000]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9008]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9016]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+10304]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9024]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9032]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9040]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9048]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+10336]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9056]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9064]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9072]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9080]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+10368]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9088]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9096]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9104]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9112]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+10400]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9120]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9128]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9136]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9144]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+10432]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9152]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9160]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9168]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9176]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+10464]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9184]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9192]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9200]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9208]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+10240], ymm0
vmovdqu64 ymmword ptr [rdi+10272], ymm1
vmovdqu64 ymmword ptr [rdi+10304], ymm2
vmovdqu64 ymmword ptr [rdi+10336], ymm3
vmovdqu64 ymmword ptr [rdi+10368], ymm4
vmovdqu64 ymmword ptr [rdi+10400], ymm5
vmovdqu64 ymmword ptr [rdi+10432], ymm6
vmovdqu64 ymmword ptr [rdi+10464], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7936]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8960]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8968]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8976]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8984]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+7968]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8992]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+9000]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+9008]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+9016]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+8000]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+9024]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+9032]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+9040]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+9048]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+8032]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+9056]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+9064]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+9072]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+9080]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+8064]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+9088]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+9096]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+9104]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+9112]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+8096]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+9120]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+9128]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+9136]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+9144]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+8128]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+9152]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+9160]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+9168]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+9176]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+8160]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+9184]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+9192]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+9200]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+9208]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+7936], ymm0
vmovdqu64 ymmword ptr [rdi+7968], ymm1
vmovdqu64 ymmword ptr [rdi+8000], ymm2
vmovdqu64 ymmword ptr [rdi+8032], ymm3
vmovdqu64 ymmword ptr [rdi+8064], ymm4
vmovdqu64 ymmword ptr [rdi+8096], ymm5
vmovdqu64 ymmword ptr [rdi+8128], ymm6
vmovdqu64 ymmword ptr [rdi+8160], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+7680]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+7712]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+7744]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+7776]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+7808]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+7840]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+7872]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+7904]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+8936]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+8944]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+8952]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+7680], ymm0
vmovdqu64 ymmword ptr [rdi+7712], ymm1
vmovdqu64 ymmword ptr [rdi+7744], ymm2
vmovdqu64 ymmword ptr [rdi+7776], ymm3
vmovdqu64 ymmword ptr [rdi+7808], ymm4
vmovdqu64 ymmword ptr [rdi+7840], ymm5
vmovdqu64 ymmword ptr [rdi+7872], ymm6
vmovdqu64 ymmword ptr [rdi+7904], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+11264]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8704]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8712]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8720]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8728]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+11296]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8736]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+8744]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+8752]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+8760]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+11328]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+8768]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+8776]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+8784]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+8792]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+11360]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+8800]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+8808]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+8816]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+8824]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+11392]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+8832]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+8840]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+8848]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+8856]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+11424]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+8864]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+8872]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+8880]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+8888]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+11456]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+8896]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+8904]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+8912]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+8920]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+11488]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+8928]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+8936]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+8944]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+8952]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+8704], ymm0
vmovdqu64 ymmword ptr [rdi+8736], ymm1
vmovdqu64 ymmword ptr [rdi+8768], ymm2
vmovdqu64 ymmword ptr [rdi+8800], ymm3
vmovdqu64 ymmword ptr [rdi+8832], ymm4
vmovdqu64 ymmword ptr [rdi+8864], ymm5
vmovdqu64 ymmword ptr [rdi+8896], ymm6
vmovdqu64 ymmword ptr [rdi+8928], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+12288]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+8960]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+8968]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+8976]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+8984]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+12320]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+8992]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+9000]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+9008]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+9016]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+12352]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+9024]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+9032]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+9040]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+9048]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+12384]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+9056]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+9064]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+9072]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+9080]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+12416]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+9088]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+9096]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+9104]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+9112]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+12448]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+9120]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+9128]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+9136]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+9144]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+12480]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+9152]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+9160]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+9168]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+9176]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+12512]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+9184]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+9192]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+9200]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+9208]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+8960], ymm0
vmovdqu64 ymmword ptr [rdi+8992], ymm1
vmovdqu64 ymmword ptr [rdi+9024], ymm2
vmovdqu64 ymmword ptr [rdi+9056], ymm3
vmovdqu64 ymmword ptr [rdi+9088], ymm4
vmovdqu64 ymmword ptr [rdi+9120], ymm5
vmovdqu64 ymmword ptr [rdi+9152], ymm6
vmovdqu64 ymmword ptr [rdi+9184], ymm7
vpermq ymm0, ymmword ptr [rdi+9216], 0
vpermq ymm8, ymmword ptr [rdi+9216], 170
vpermq ymm1, ymmword ptr [rdi+9248], 0
vpermq ymm9, ymmword ptr [rdi+9248], 170
vpermq ymm2, ymmword ptr [rdi+9280], 0
vpermq ymm10, ymmword ptr [rdi+9280], 170
vpermq ymm3, ymmword ptr [rdi+9312], 0
vpermq ymm11, ymmword ptr [rdi+9312], 170
vpermq ymm4, ymmword ptr [rdi+9344], 0
vpermq ymm12, ymmword ptr [rdi+9344], 170
vpermq ymm5, ymmword ptr [rdi+9376], 0
vpermq ymm13, ymmword ptr [rdi+9376], 170
vpermq ymm6, ymmword ptr [rdi+9408], 0
vpermq ymm14, ymmword ptr [rdi+9408], 170
vpermq ymm7, ymmword ptr [rdi+9440], 0
vpermq ymm15, ymmword ptr [rdi+9440], 170
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+9216], ymm0
vmovdqu64 ymmword ptr [rdi+9248], ymm1
vmovdqu64 ymmword ptr [rdi+9280], ymm2
vmovdqu64 ymmword ptr [rdi+9312], ymm3
vmovdqu64 ymmword ptr [rdi+9344], ymm4
vmovdqu64 ymmword ptr [rdi+9376], ymm5
vmovdqu64 ymmword ptr [rdi+9408], ymm6
vmovdqu64 ymmword ptr [rdi+9440], ymm7
mov rax, qword ptr [rdi+36000]
shr rax, 1
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36064], al
mov byte ptr [rdi+36160], cl
mov rax, qword ptr [rdi+36000]
shr rax, 5
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36065], al
mov byte ptr [rdi+36161], cl
mov rax, qword ptr [rdi+36000]
shr rax, 9
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36066], al
mov byte ptr [rdi+36162], cl
mov rax, qword ptr [rdi+36000]
shr rax, 13
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36067], al
mov byte ptr [rdi+36163], cl
mov rax, qword ptr [rdi+36000]
shr rax, 17
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36068], al
mov byte ptr [rdi+36164], cl
mov rax, qword ptr [rdi+36000]
shr rax, 21
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36069], al
mov byte ptr [rdi+36165], cl
mov rax, qword ptr [rdi+36000]
shr rax, 25
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36070], al
mov byte ptr [rdi+36166], cl
mov rax, qword ptr [rdi+36000]
shr rax, 29
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36071], al
mov byte ptr [rdi+36167], cl
mov rax, qword ptr [rdi+36000]
shr rax, 33
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36072], al
mov byte ptr [rdi+36168], cl
mov rax, qword ptr [rdi+36000]
shr rax, 37
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36073], al
mov byte ptr [rdi+36169], cl
mov rax, qword ptr [rdi+36000]
shr rax, 41
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36074], al
mov byte ptr [rdi+36170], cl
mov rax, qword ptr [rdi+36000]
shr rax, 45
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36075], al
mov byte ptr [rdi+36171], cl
mov rax, qword ptr [rdi+36000]
shr rax, 49
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36076], al
mov byte ptr [rdi+36172], cl
mov rax, qword ptr [rdi+36000]
shr rax, 53
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36077], al
mov byte ptr [rdi+36173], cl
mov rax, qword ptr [rdi+36000]
shr rax, 57
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36078], al
mov byte ptr [rdi+36174], cl
mov rax, qword ptr [rdi+36000]
shr rax, 61
mov rdx, qword ptr [rdi+36008]
shl rdx, 3
or rax, rdx
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36079], al
mov byte ptr [rdi+36175], cl
mov rax, qword ptr [rdi+36008]
shr rax, 1
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36080], al
mov byte ptr [rdi+36176], cl
mov rax, qword ptr [rdi+36008]
shr rax, 5
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36081], al
mov byte ptr [rdi+36177], cl
mov rax, qword ptr [rdi+36008]
shr rax, 9
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36082], al
mov byte ptr [rdi+36178], cl
mov rax, qword ptr [rdi+36008]
shr rax, 13
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36083], al
mov byte ptr [rdi+36179], cl
mov rax, qword ptr [rdi+36008]
shr rax, 17
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36084], al
mov byte ptr [rdi+36180], cl
mov rax, qword ptr [rdi+36008]
shr rax, 21
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36085], al
mov byte ptr [rdi+36181], cl
mov rax, qword ptr [rdi+36008]
shr rax, 25
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36086], al
mov byte ptr [rdi+36182], cl
mov rax, qword ptr [rdi+36008]
shr rax, 29
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36087], al
mov byte ptr [rdi+36183], cl
mov rax, qword ptr [rdi+36008]
shr rax, 33
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36088], al
mov byte ptr [rdi+36184], cl
mov rax, qword ptr [rdi+36008]
shr rax, 37
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36089], al
mov byte ptr [rdi+36185], cl
mov rax, qword ptr [rdi+36008]
shr rax, 41
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36090], al
mov byte ptr [rdi+36186], cl
mov rax, qword ptr [rdi+36008]
shr rax, 45
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36091], al
mov byte ptr [rdi+36187], cl
mov rax, qword ptr [rdi+36008]
shr rax, 49
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36092], al
mov byte ptr [rdi+36188], cl
mov rax, qword ptr [rdi+36008]
shr rax, 53
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36093], al
mov byte ptr [rdi+36189], cl
mov rax, qword ptr [rdi+36008]
shr rax, 57
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36094], al
mov byte ptr [rdi+36190], cl
mov rax, qword ptr [rdi+36008]
shr rax, 61
mov rdx, qword ptr [rdi+36016]
shl rdx, 3
or rax, rdx
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36095], al
mov byte ptr [rdi+36191], cl
mov rax, qword ptr [rdi+36016]
shr rax, 1
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36096], al
mov byte ptr [rdi+36192], cl
mov rax, qword ptr [rdi+36016]
shr rax, 5
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36097], al
mov byte ptr [rdi+36193], cl
mov rax, qword ptr [rdi+36016]
shr rax, 9
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36098], al
mov byte ptr [rdi+36194], cl
mov rax, qword ptr [rdi+36016]
shr rax, 13
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36099], al
mov byte ptr [rdi+36195], cl
mov rax, qword ptr [rdi+36016]
shr rax, 17
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36100], al
mov byte ptr [rdi+36196], cl
mov rax, qword ptr [rdi+36016]
shr rax, 21
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36101], al
mov byte ptr [rdi+36197], cl
mov rax, qword ptr [rdi+36016]
shr rax, 25
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36102], al
mov byte ptr [rdi+36198], cl
mov rax, qword ptr [rdi+36016]
shr rax, 29
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36103], al
mov byte ptr [rdi+36199], cl
mov rax, qword ptr [rdi+36016]
shr rax, 33
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36104], al
mov byte ptr [rdi+36200], cl
mov rax, qword ptr [rdi+36016]
shr rax, 37
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36105], al
mov byte ptr [rdi+36201], cl
mov rax, qword ptr [rdi+36016]
shr rax, 41
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36106], al
mov byte ptr [rdi+36202], cl
mov rax, qword ptr [rdi+36016]
shr rax, 45
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36107], al
mov byte ptr [rdi+36203], cl
mov rax, qword ptr [rdi+36016]
shr rax, 49
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36108], al
mov byte ptr [rdi+36204], cl
mov rax, qword ptr [rdi+36016]
shr rax, 53
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36109], al
mov byte ptr [rdi+36205], cl
mov rax, qword ptr [rdi+36016]
shr rax, 57
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36110], al
mov byte ptr [rdi+36206], cl
mov rax, qword ptr [rdi+36016]
shr rax, 61
mov rdx, qword ptr [rdi+36024]
shl rdx, 3
or rax, rdx
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36111], al
mov byte ptr [rdi+36207], cl
mov rax, qword ptr [rdi+36024]
shr rax, 1
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36112], al
mov byte ptr [rdi+36208], cl
mov rax, qword ptr [rdi+36024]
shr rax, 5
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36113], al
mov byte ptr [rdi+36209], cl
mov rax, qword ptr [rdi+36024]
shr rax, 9
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36114], al
mov byte ptr [rdi+36210], cl
mov rax, qword ptr [rdi+36024]
shr rax, 13
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36115], al
mov byte ptr [rdi+36211], cl
mov rax, qword ptr [rdi+36024]
shr rax, 17
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36116], al
mov byte ptr [rdi+36212], cl
mov rax, qword ptr [rdi+36024]
shr rax, 21
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36117], al
mov byte ptr [rdi+36213], cl
mov rax, qword ptr [rdi+36024]
shr rax, 25
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36118], al
mov byte ptr [rdi+36214], cl
mov rax, qword ptr [rdi+36024]
shr rax, 29
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36119], al
mov byte ptr [rdi+36215], cl
mov rax, qword ptr [rdi+36024]
shr rax, 33
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36120], al
mov byte ptr [rdi+36216], cl
mov rax, qword ptr [rdi+36024]
shr rax, 37
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36121], al
mov byte ptr [rdi+36217], cl
mov rax, qword ptr [rdi+36024]
shr rax, 41
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36122], al
mov byte ptr [rdi+36218], cl
mov rax, qword ptr [rdi+36024]
shr rax, 45
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36123], al
mov byte ptr [rdi+36219], cl
mov rax, qword ptr [rdi+36024]
shr rax, 49
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36124], al
mov byte ptr [rdi+36220], cl
mov rax, qword ptr [rdi+36024]
shr rax, 53
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36125], al
mov byte ptr [rdi+36221], cl
mov rax, qword ptr [rdi+36024]
shr rax, 57
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36126], al
mov byte ptr [rdi+36222], cl
mov rax, qword ptr [rdi+36024]
shr rax, 61
mov rdx, qword ptr [rdi+36032]
shl rdx, 3
or rax, rdx
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36127], al
mov byte ptr [rdi+36223], cl
mov rax, qword ptr [rdi+36032]
shr rax, 1
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36128], al
mov byte ptr [rdi+36224], cl
mov rax, qword ptr [rdi+36032]
shr rax, 5
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36129], al
mov byte ptr [rdi+36225], cl
mov rax, qword ptr [rdi+36032]
shr rax, 9
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36130], al
mov byte ptr [rdi+36226], cl
mov rax, qword ptr [rdi+36032]
shr rax, 13
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36131], al
mov byte ptr [rdi+36227], cl
mov rax, qword ptr [rdi+36032]
shr rax, 17
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36132], al
mov byte ptr [rdi+36228], cl
mov rax, qword ptr [rdi+36032]
shr rax, 21
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36133], al
mov byte ptr [rdi+36229], cl
mov rax, qword ptr [rdi+36032]
shr rax, 25
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36134], al
mov byte ptr [rdi+36230], cl
mov rax, qword ptr [rdi+36032]
shr rax, 29
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36135], al
mov byte ptr [rdi+36231], cl
mov rax, qword ptr [rdi+36032]
shr rax, 33
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36136], al
mov byte ptr [rdi+36232], cl
mov rax, qword ptr [rdi+36032]
shr rax, 37
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36137], al
mov byte ptr [rdi+36233], cl
mov rax, qword ptr [rdi+36032]
shr rax, 41
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36138], al
mov byte ptr [rdi+36234], cl
mov rax, qword ptr [rdi+36032]
shr rax, 45
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36139], al
mov byte ptr [rdi+36235], cl
mov rax, qword ptr [rdi+36032]
shr rax, 49
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36140], al
mov byte ptr [rdi+36236], cl
mov rax, qword ptr [rdi+36032]
shr rax, 53
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36141], al
mov byte ptr [rdi+36237], cl
mov rax, qword ptr [rdi+36032]
shr rax, 57
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36142], al
mov byte ptr [rdi+36238], cl
mov rax, qword ptr [rdi+36032]
shr rax, 61
mov rdx, qword ptr [rdi+36040]
shl rdx, 3
or rax, rdx
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36143], al
mov byte ptr [rdi+36239], cl
mov rax, qword ptr [rdi+36040]
shr rax, 1
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36144], al
mov byte ptr [rdi+36240], cl
mov rax, qword ptr [rdi+36040]
shr rax, 5
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36145], al
mov byte ptr [rdi+36241], cl
mov rax, qword ptr [rdi+36040]
shr rax, 9
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36146], al
mov byte ptr [rdi+36242], cl
mov rax, qword ptr [rdi+36040]
shr rax, 13
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36147], al
mov byte ptr [rdi+36243], cl
mov rax, qword ptr [rdi+36040]
shr rax, 17
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36148], al
mov byte ptr [rdi+36244], cl
mov rax, qword ptr [rdi+36040]
shr rax, 21
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36149], al
mov byte ptr [rdi+36245], cl
mov rax, qword ptr [rdi+36040]
shr rax, 25
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36150], al
mov byte ptr [rdi+36246], cl
mov rax, qword ptr [rdi+36040]
shr rax, 29
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36151], al
mov byte ptr [rdi+36247], cl
mov rax, qword ptr [rdi+36040]
shr rax, 33
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36152], al
mov byte ptr [rdi+36248], cl
mov rax, qword ptr [rdi+36040]
shr rax, 37
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36153], al
mov byte ptr [rdi+36249], cl
mov rax, qword ptr [rdi+36040]
shr rax, 41
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36154], al
mov byte ptr [rdi+36250], cl
mov rax, qword ptr [rdi+36040]
shr rax, 45
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36155], al
mov byte ptr [rdi+36251], cl
mov rax, qword ptr [rdi+36040]
shr rax, 49
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36156], al
mov byte ptr [rdi+36252], cl
mov rax, qword ptr [rdi+36040]
shr rax, 53
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36157], al
mov byte ptr [rdi+36253], cl
mov rax, qword ptr [rdi+36040]
shr rax, 57
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36158], al
mov byte ptr [rdi+36254], cl
mov rax, qword ptr [rdi+36040]
shr rax, 61
mov rdx, qword ptr [rdi+36048]
shl rdx, 3
or rax, rdx
and eax, 15
mov ecx, eax
shr ecx, 3
imul r8d, ecx, 7
mov edx, 7
sub edx, r8d
and eax, 7
xor eax, edx
mov byte ptr [rdi+36159], al
mov byte ptr [rdi+36255], cl
mov ebx, 20
104:
mov eax, dword ptr [rdi+rbx+36064]
mov ecx, eax
xor ecx, 16843009
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k1, ecx
mov ecx, eax
xor ecx, 33686018
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k2, ecx
mov ecx, eax
xor ecx, 50529027
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k3, ecx
mov ecx, eax
xor ecx, 67372036
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k4, ecx
mov ecx, eax
xor ecx, 84215045
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k5, ecx
mov ecx, eax
xor ecx, 101058054
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k6, ecx
mov ecx, eax
xor ecx, 117901063
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k7, ecx
vpbroadcastq ymm16, qword ptr [rdi+10752]
vpbroadcastq ymm17, qword ptr [rdi+9728]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12800]
vpbroadcastq ymm17 {{k1}}, qword ptr [rdi+11776]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+9984]
vpbroadcastq ymm17 {{k2}}, qword ptr [rdi+9472]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10496]
vpbroadcastq ymm17 {{k3}}, qword ptr [rdi+10240]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8192]
vpbroadcastq ymm17 {{k4}}, qword ptr [rdi+7936]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11008]
vpbroadcastq ymm17 {{k5}}, qword ptr [rdi+7680]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11520]
vpbroadcastq ymm17 {{k6}}, qword ptr [rdi+8704]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8448]
vpbroadcastq ymm17 {{k7}}, qword ptr [rdi+8960]
vmovdqu64 ymmword ptr [rdi+4608], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10784]
vpbroadcastq ymm18, qword ptr [rdi+9760]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12832]
vpbroadcastq ymm18 {{k1}}, qword ptr [rdi+11808]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10016]
vpbroadcastq ymm18 {{k2}}, qword ptr [rdi+9504]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10528]
vpbroadcastq ymm18 {{k3}}, qword ptr [rdi+10272]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8224]
vpbroadcastq ymm18 {{k4}}, qword ptr [rdi+7968]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11040]
vpbroadcastq ymm18 {{k5}}, qword ptr [rdi+7712]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11552]
vpbroadcastq ymm18 {{k6}}, qword ptr [rdi+8736]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8480]
vpbroadcastq ymm18 {{k7}}, qword ptr [rdi+8992]
vmovdqu64 ymmword ptr [rdi+4640], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10816]
vpbroadcastq ymm19, qword ptr [rdi+9792]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12864]
vpbroadcastq ymm19 {{k1}}, qword ptr [rdi+11840]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10048]
vpbroadcastq ymm19 {{k2}}, qword ptr [rdi+9536]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10560]
vpbroadcastq ymm19 {{k3}}, qword ptr [rdi+10304]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8256]
vpbroadcastq ymm19 {{k4}}, qword ptr [rdi+8000]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11072]
vpbroadcastq ymm19 {{k5}}, qword ptr [rdi+7744]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11584]
vpbroadcastq ymm19 {{k6}}, qword ptr [rdi+8768]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8512]
vpbroadcastq ymm19 {{k7}}, qword ptr [rdi+9024]
vmovdqu64 ymmword ptr [rdi+4672], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10848]
vpbroadcastq ymm20, qword ptr [rdi+9824]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12896]
vpbroadcastq ymm20 {{k1}}, qword ptr [rdi+11872]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10080]
vpbroadcastq ymm20 {{k2}}, qword ptr [rdi+9568]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10592]
vpbroadcastq ymm20 {{k3}}, qword ptr [rdi+10336]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8288]
vpbroadcastq ymm20 {{k4}}, qword ptr [rdi+8032]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11104]
vpbroadcastq ymm20 {{k5}}, qword ptr [rdi+7776]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11616]
vpbroadcastq ymm20 {{k6}}, qword ptr [rdi+8800]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8544]
vpbroadcastq ymm20 {{k7}}, qword ptr [rdi+9056]
vmovdqu64 ymmword ptr [rdi+4704], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10880]
vpbroadcastq ymm21, qword ptr [rdi+9856]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12928]
vpbroadcastq ymm21 {{k1}}, qword ptr [rdi+11904]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10112]
vpbroadcastq ymm21 {{k2}}, qword ptr [rdi+9600]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10624]
vpbroadcastq ymm21 {{k3}}, qword ptr [rdi+10368]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8320]
vpbroadcastq ymm21 {{k4}}, qword ptr [rdi+8064]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11136]
vpbroadcastq ymm21 {{k5}}, qword ptr [rdi+7808]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11648]
vpbroadcastq ymm21 {{k6}}, qword ptr [rdi+8832]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8576]
vpbroadcastq ymm21 {{k7}}, qword ptr [rdi+9088]
vmovdqu64 ymmword ptr [rdi+4736], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10912]
vpbroadcastq ymm22, qword ptr [rdi+9888]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12960]
vpbroadcastq ymm22 {{k1}}, qword ptr [rdi+11936]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10144]
vpbroadcastq ymm22 {{k2}}, qword ptr [rdi+9632]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10656]
vpbroadcastq ymm22 {{k3}}, qword ptr [rdi+10400]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8352]
vpbroadcastq ymm22 {{k4}}, qword ptr [rdi+8096]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11168]
vpbroadcastq ymm22 {{k5}}, qword ptr [rdi+7840]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11680]
vpbroadcastq ymm22 {{k6}}, qword ptr [rdi+8864]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8608]
vpbroadcastq ymm22 {{k7}}, qword ptr [rdi+9120]
vmovdqu64 ymmword ptr [rdi+4768], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10944]
vpbroadcastq ymm23, qword ptr [rdi+9920]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12992]
vpbroadcastq ymm23 {{k1}}, qword ptr [rdi+11968]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10176]
vpbroadcastq ymm23 {{k2}}, qword ptr [rdi+9664]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10688]
vpbroadcastq ymm23 {{k3}}, qword ptr [rdi+10432]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8384]
vpbroadcastq ymm23 {{k4}}, qword ptr [rdi+8128]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11200]
vpbroadcastq ymm23 {{k5}}, qword ptr [rdi+7872]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11712]
vpbroadcastq ymm23 {{k6}}, qword ptr [rdi+8896]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8640]
vpbroadcastq ymm23 {{k7}}, qword ptr [rdi+9152]
vmovdqu64 ymmword ptr [rdi+4800], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10976]
vpbroadcastq ymm24, qword ptr [rdi+9952]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+13024]
vpbroadcastq ymm24 {{k1}}, qword ptr [rdi+12000]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10208]
vpbroadcastq ymm24 {{k2}}, qword ptr [rdi+9696]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10720]
vpbroadcastq ymm24 {{k3}}, qword ptr [rdi+10464]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8416]
vpbroadcastq ymm24 {{k4}}, qword ptr [rdi+8160]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11232]
vpbroadcastq ymm24 {{k5}}, qword ptr [rdi+7904]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11744]
vpbroadcastq ymm24 {{k6}}, qword ptr [rdi+8928]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8672]
vpbroadcastq ymm24 {{k7}}, qword ptr [rdi+9184]
vmovdqu64 ymmword ptr [rdi+4832], ymm16
mov eax, dword ptr [rdi+rbx+36160]
imul eax, eax, 0x01020408
shr eax, 24
xor eax, 15
kmovw k1, eax
vpbroadcastq ymm30, qword ptr [r10+2464]
vpsubq ymm31, ymm30, ymm17
vmovdqa64 ymm17 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+4864], ymm17
vpbroadcastq ymm30, qword ptr [r10+2472]
vpsubq ymm31, ymm30, ymm18
vmovdqa64 ymm18 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+4896], ymm18
vpbroadcastq ymm30, qword ptr [r10+2480]
vpsubq ymm31, ymm30, ymm19
vmovdqa64 ymm19 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+4928], ymm19
vpbroadcastq ymm30, qword ptr [r10+2488]
vpsubq ymm31, ymm30, ymm20
vmovdqa64 ymm20 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+4960], ymm20
vpbroadcastq ymm30, qword ptr [r10+2496]
vpsubq ymm31, ymm30, ymm21
vmovdqa64 ymm21 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+4992], ymm21
vpbroadcastq ymm30, qword ptr [r10+2504]
vpsubq ymm31, ymm30, ymm22
vmovdqa64 ymm22 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5024], ymm22
vpbroadcastq ymm30, qword ptr [r10+2512]
vpsubq ymm31, ymm30, ymm23
vmovdqa64 ymm23 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5056], ymm23
vpbroadcastq ymm30, qword ptr [r10+2520]
vpsubq ymm31, ymm30, ymm24
vmovdqa64 ymm24 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5088], ymm24
mov eax, dword ptr [rdi+rbx+36088]
mov ecx, eax
xor ecx, 16843009
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k1, ecx
mov ecx, eax
xor ecx, 33686018
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k2, ecx
mov ecx, eax
xor ecx, 50529027
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k3, ecx
mov ecx, eax
xor ecx, 67372036
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k4, ecx
mov ecx, eax
xor ecx, 84215045
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k5, ecx
mov ecx, eax
xor ecx, 101058054
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k6, ecx
mov ecx, eax
xor ecx, 117901063
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k7, ecx
vpbroadcastq ymm16, qword ptr [rdi+10760]
vpbroadcastq ymm17, qword ptr [rdi+9736]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12808]
vpbroadcastq ymm17 {{k1}}, qword ptr [rdi+11784]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+9992]
vpbroadcastq ymm17 {{k2}}, qword ptr [rdi+9480]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10504]
vpbroadcastq ymm17 {{k3}}, qword ptr [rdi+10248]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8200]
vpbroadcastq ymm17 {{k4}}, qword ptr [rdi+7944]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11016]
vpbroadcastq ymm17 {{k5}}, qword ptr [rdi+7688]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11528]
vpbroadcastq ymm17 {{k6}}, qword ptr [rdi+8712]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8456]
vpbroadcastq ymm17 {{k7}}, qword ptr [rdi+8968]
vmovdqu64 ymmword ptr [rdi+5120], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10792]
vpbroadcastq ymm18, qword ptr [rdi+9768]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12840]
vpbroadcastq ymm18 {{k1}}, qword ptr [rdi+11816]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10024]
vpbroadcastq ymm18 {{k2}}, qword ptr [rdi+9512]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10536]
vpbroadcastq ymm18 {{k3}}, qword ptr [rdi+10280]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8232]
vpbroadcastq ymm18 {{k4}}, qword ptr [rdi+7976]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11048]
vpbroadcastq ymm18 {{k5}}, qword ptr [rdi+7720]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11560]
vpbroadcastq ymm18 {{k6}}, qword ptr [rdi+8744]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8488]
vpbroadcastq ymm18 {{k7}}, qword ptr [rdi+9000]
vmovdqu64 ymmword ptr [rdi+5152], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10824]
vpbroadcastq ymm19, qword ptr [rdi+9800]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12872]
vpbroadcastq ymm19 {{k1}}, qword ptr [rdi+11848]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10056]
vpbroadcastq ymm19 {{k2}}, qword ptr [rdi+9544]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10568]
vpbroadcastq ymm19 {{k3}}, qword ptr [rdi+10312]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8264]
vpbroadcastq ymm19 {{k4}}, qword ptr [rdi+8008]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11080]
vpbroadcastq ymm19 {{k5}}, qword ptr [rdi+7752]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11592]
vpbroadcastq ymm19 {{k6}}, qword ptr [rdi+8776]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8520]
vpbroadcastq ymm19 {{k7}}, qword ptr [rdi+9032]
vmovdqu64 ymmword ptr [rdi+5184], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10856]
vpbroadcastq ymm20, qword ptr [rdi+9832]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12904]
vpbroadcastq ymm20 {{k1}}, qword ptr [rdi+11880]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10088]
vpbroadcastq ymm20 {{k2}}, qword ptr [rdi+9576]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10600]
vpbroadcastq ymm20 {{k3}}, qword ptr [rdi+10344]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8296]
vpbroadcastq ymm20 {{k4}}, qword ptr [rdi+8040]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11112]
vpbroadcastq ymm20 {{k5}}, qword ptr [rdi+7784]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11624]
vpbroadcastq ymm20 {{k6}}, qword ptr [rdi+8808]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8552]
vpbroadcastq ymm20 {{k7}}, qword ptr [rdi+9064]
vmovdqu64 ymmword ptr [rdi+5216], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10888]
vpbroadcastq ymm21, qword ptr [rdi+9864]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12936]
vpbroadcastq ymm21 {{k1}}, qword ptr [rdi+11912]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10120]
vpbroadcastq ymm21 {{k2}}, qword ptr [rdi+9608]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10632]
vpbroadcastq ymm21 {{k3}}, qword ptr [rdi+10376]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8328]
vpbroadcastq ymm21 {{k4}}, qword ptr [rdi+8072]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11144]
vpbroadcastq ymm21 {{k5}}, qword ptr [rdi+7816]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11656]
vpbroadcastq ymm21 {{k6}}, qword ptr [rdi+8840]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8584]
vpbroadcastq ymm21 {{k7}}, qword ptr [rdi+9096]
vmovdqu64 ymmword ptr [rdi+5248], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10920]
vpbroadcastq ymm22, qword ptr [rdi+9896]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12968]
vpbroadcastq ymm22 {{k1}}, qword ptr [rdi+11944]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10152]
vpbroadcastq ymm22 {{k2}}, qword ptr [rdi+9640]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10664]
vpbroadcastq ymm22 {{k3}}, qword ptr [rdi+10408]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8360]
vpbroadcastq ymm22 {{k4}}, qword ptr [rdi+8104]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11176]
vpbroadcastq ymm22 {{k5}}, qword ptr [rdi+7848]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11688]
vpbroadcastq ymm22 {{k6}}, qword ptr [rdi+8872]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8616]
vpbroadcastq ymm22 {{k7}}, qword ptr [rdi+9128]
vmovdqu64 ymmword ptr [rdi+5280], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10952]
vpbroadcastq ymm23, qword ptr [rdi+9928]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+13000]
vpbroadcastq ymm23 {{k1}}, qword ptr [rdi+11976]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10184]
vpbroadcastq ymm23 {{k2}}, qword ptr [rdi+9672]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10696]
vpbroadcastq ymm23 {{k3}}, qword ptr [rdi+10440]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8392]
vpbroadcastq ymm23 {{k4}}, qword ptr [rdi+8136]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11208]
vpbroadcastq ymm23 {{k5}}, qword ptr [rdi+7880]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11720]
vpbroadcastq ymm23 {{k6}}, qword ptr [rdi+8904]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8648]
vpbroadcastq ymm23 {{k7}}, qword ptr [rdi+9160]
vmovdqu64 ymmword ptr [rdi+5312], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10984]
vpbroadcastq ymm24, qword ptr [rdi+9960]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+13032]
vpbroadcastq ymm24 {{k1}}, qword ptr [rdi+12008]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10216]
vpbroadcastq ymm24 {{k2}}, qword ptr [rdi+9704]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10728]
vpbroadcastq ymm24 {{k3}}, qword ptr [rdi+10472]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8424]
vpbroadcastq ymm24 {{k4}}, qword ptr [rdi+8168]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11240]
vpbroadcastq ymm24 {{k5}}, qword ptr [rdi+7912]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11752]
vpbroadcastq ymm24 {{k6}}, qword ptr [rdi+8936]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8680]
vpbroadcastq ymm24 {{k7}}, qword ptr [rdi+9192]
vmovdqu64 ymmword ptr [rdi+5344], ymm16
mov eax, dword ptr [rdi+rbx+36184]
imul eax, eax, 0x01020408
shr eax, 24
xor eax, 15
kmovw k1, eax
vpbroadcastq ymm30, qword ptr [r10+2464]
vpsubq ymm31, ymm30, ymm17
vmovdqa64 ymm17 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5376], ymm17
vpbroadcastq ymm30, qword ptr [r10+2472]
vpsubq ymm31, ymm30, ymm18
vmovdqa64 ymm18 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5408], ymm18
vpbroadcastq ymm30, qword ptr [r10+2480]
vpsubq ymm31, ymm30, ymm19
vmovdqa64 ymm19 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5440], ymm19
vpbroadcastq ymm30, qword ptr [r10+2488]
vpsubq ymm31, ymm30, ymm20
vmovdqa64 ymm20 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5472], ymm20
vpbroadcastq ymm30, qword ptr [r10+2496]
vpsubq ymm31, ymm30, ymm21
vmovdqa64 ymm21 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5504], ymm21
vpbroadcastq ymm30, qword ptr [r10+2504]
vpsubq ymm31, ymm30, ymm22
vmovdqa64 ymm22 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5536], ymm22
vpbroadcastq ymm30, qword ptr [r10+2512]
vpsubq ymm31, ymm30, ymm23
vmovdqa64 ymm23 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5568], ymm23
vpbroadcastq ymm30, qword ptr [r10+2520]
vpsubq ymm31, ymm30, ymm24
vmovdqa64 ymm24 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5600], ymm24
mov eax, dword ptr [rdi+rbx+36112]
mov ecx, eax
xor ecx, 16843009
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k1, ecx
mov ecx, eax
xor ecx, 33686018
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k2, ecx
mov ecx, eax
xor ecx, 50529027
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k3, ecx
mov ecx, eax
xor ecx, 67372036
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k4, ecx
mov ecx, eax
xor ecx, 84215045
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k5, ecx
mov ecx, eax
xor ecx, 101058054
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k6, ecx
mov ecx, eax
xor ecx, 117901063
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k7, ecx
vpbroadcastq ymm16, qword ptr [rdi+10768]
vpbroadcastq ymm17, qword ptr [rdi+9744]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12816]
vpbroadcastq ymm17 {{k1}}, qword ptr [rdi+11792]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10000]
vpbroadcastq ymm17 {{k2}}, qword ptr [rdi+9488]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10512]
vpbroadcastq ymm17 {{k3}}, qword ptr [rdi+10256]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8208]
vpbroadcastq ymm17 {{k4}}, qword ptr [rdi+7952]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11024]
vpbroadcastq ymm17 {{k5}}, qword ptr [rdi+7696]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11536]
vpbroadcastq ymm17 {{k6}}, qword ptr [rdi+8720]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8464]
vpbroadcastq ymm17 {{k7}}, qword ptr [rdi+8976]
vmovdqu64 ymmword ptr [rdi+5632], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10800]
vpbroadcastq ymm18, qword ptr [rdi+9776]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12848]
vpbroadcastq ymm18 {{k1}}, qword ptr [rdi+11824]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10032]
vpbroadcastq ymm18 {{k2}}, qword ptr [rdi+9520]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10544]
vpbroadcastq ymm18 {{k3}}, qword ptr [rdi+10288]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8240]
vpbroadcastq ymm18 {{k4}}, qword ptr [rdi+7984]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11056]
vpbroadcastq ymm18 {{k5}}, qword ptr [rdi+7728]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11568]
vpbroadcastq ymm18 {{k6}}, qword ptr [rdi+8752]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8496]
vpbroadcastq ymm18 {{k7}}, qword ptr [rdi+9008]
vmovdqu64 ymmword ptr [rdi+5664], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10832]
vpbroadcastq ymm19, qword ptr [rdi+9808]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12880]
vpbroadcastq ymm19 {{k1}}, qword ptr [rdi+11856]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10064]
vpbroadcastq ymm19 {{k2}}, qword ptr [rdi+9552]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10576]
vpbroadcastq ymm19 {{k3}}, qword ptr [rdi+10320]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8272]
vpbroadcastq ymm19 {{k4}}, qword ptr [rdi+8016]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11088]
vpbroadcastq ymm19 {{k5}}, qword ptr [rdi+7760]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11600]
vpbroadcastq ymm19 {{k6}}, qword ptr [rdi+8784]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8528]
vpbroadcastq ymm19 {{k7}}, qword ptr [rdi+9040]
vmovdqu64 ymmword ptr [rdi+5696], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10864]
vpbroadcastq ymm20, qword ptr [rdi+9840]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12912]
vpbroadcastq ymm20 {{k1}}, qword ptr [rdi+11888]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10096]
vpbroadcastq ymm20 {{k2}}, qword ptr [rdi+9584]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10608]
vpbroadcastq ymm20 {{k3}}, qword ptr [rdi+10352]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8304]
vpbroadcastq ymm20 {{k4}}, qword ptr [rdi+8048]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11120]
vpbroadcastq ymm20 {{k5}}, qword ptr [rdi+7792]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11632]
vpbroadcastq ymm20 {{k6}}, qword ptr [rdi+8816]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8560]
vpbroadcastq ymm20 {{k7}}, qword ptr [rdi+9072]
vmovdqu64 ymmword ptr [rdi+5728], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10896]
vpbroadcastq ymm21, qword ptr [rdi+9872]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12944]
vpbroadcastq ymm21 {{k1}}, qword ptr [rdi+11920]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10128]
vpbroadcastq ymm21 {{k2}}, qword ptr [rdi+9616]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10640]
vpbroadcastq ymm21 {{k3}}, qword ptr [rdi+10384]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8336]
vpbroadcastq ymm21 {{k4}}, qword ptr [rdi+8080]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11152]
vpbroadcastq ymm21 {{k5}}, qword ptr [rdi+7824]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11664]
vpbroadcastq ymm21 {{k6}}, qword ptr [rdi+8848]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8592]
vpbroadcastq ymm21 {{k7}}, qword ptr [rdi+9104]
vmovdqu64 ymmword ptr [rdi+5760], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10928]
vpbroadcastq ymm22, qword ptr [rdi+9904]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12976]
vpbroadcastq ymm22 {{k1}}, qword ptr [rdi+11952]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10160]
vpbroadcastq ymm22 {{k2}}, qword ptr [rdi+9648]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10672]
vpbroadcastq ymm22 {{k3}}, qword ptr [rdi+10416]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8368]
vpbroadcastq ymm22 {{k4}}, qword ptr [rdi+8112]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11184]
vpbroadcastq ymm22 {{k5}}, qword ptr [rdi+7856]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11696]
vpbroadcastq ymm22 {{k6}}, qword ptr [rdi+8880]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8624]
vpbroadcastq ymm22 {{k7}}, qword ptr [rdi+9136]
vmovdqu64 ymmword ptr [rdi+5792], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10960]
vpbroadcastq ymm23, qword ptr [rdi+9936]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+13008]
vpbroadcastq ymm23 {{k1}}, qword ptr [rdi+11984]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10192]
vpbroadcastq ymm23 {{k2}}, qword ptr [rdi+9680]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10704]
vpbroadcastq ymm23 {{k3}}, qword ptr [rdi+10448]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8400]
vpbroadcastq ymm23 {{k4}}, qword ptr [rdi+8144]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11216]
vpbroadcastq ymm23 {{k5}}, qword ptr [rdi+7888]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11728]
vpbroadcastq ymm23 {{k6}}, qword ptr [rdi+8912]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8656]
vpbroadcastq ymm23 {{k7}}, qword ptr [rdi+9168]
vmovdqu64 ymmword ptr [rdi+5824], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10992]
vpbroadcastq ymm24, qword ptr [rdi+9968]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+13040]
vpbroadcastq ymm24 {{k1}}, qword ptr [rdi+12016]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10224]
vpbroadcastq ymm24 {{k2}}, qword ptr [rdi+9712]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10736]
vpbroadcastq ymm24 {{k3}}, qword ptr [rdi+10480]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8432]
vpbroadcastq ymm24 {{k4}}, qword ptr [rdi+8176]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11248]
vpbroadcastq ymm24 {{k5}}, qword ptr [rdi+7920]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11760]
vpbroadcastq ymm24 {{k6}}, qword ptr [rdi+8944]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8688]
vpbroadcastq ymm24 {{k7}}, qword ptr [rdi+9200]
vmovdqu64 ymmword ptr [rdi+5856], ymm16
mov eax, dword ptr [rdi+rbx+36208]
imul eax, eax, 0x01020408
shr eax, 24
xor eax, 15
kmovw k1, eax
vpbroadcastq ymm30, qword ptr [r10+2464]
vpsubq ymm31, ymm30, ymm17
vmovdqa64 ymm17 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5888], ymm17
vpbroadcastq ymm30, qword ptr [r10+2472]
vpsubq ymm31, ymm30, ymm18
vmovdqa64 ymm18 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5920], ymm18
vpbroadcastq ymm30, qword ptr [r10+2480]
vpsubq ymm31, ymm30, ymm19
vmovdqa64 ymm19 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5952], ymm19
vpbroadcastq ymm30, qword ptr [r10+2488]
vpsubq ymm31, ymm30, ymm20
vmovdqa64 ymm20 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+5984], ymm20
vpbroadcastq ymm30, qword ptr [r10+2496]
vpsubq ymm31, ymm30, ymm21
vmovdqa64 ymm21 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6016], ymm21
vpbroadcastq ymm30, qword ptr [r10+2504]
vpsubq ymm31, ymm30, ymm22
vmovdqa64 ymm22 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6048], ymm22
vpbroadcastq ymm30, qword ptr [r10+2512]
vpsubq ymm31, ymm30, ymm23
vmovdqa64 ymm23 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6080], ymm23
vpbroadcastq ymm30, qword ptr [r10+2520]
vpsubq ymm31, ymm30, ymm24
vmovdqa64 ymm24 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6112], ymm24
mov eax, dword ptr [rdi+rbx+36136]
mov ecx, eax
xor ecx, 16843009
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k1, ecx
mov ecx, eax
xor ecx, 33686018
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k2, ecx
mov ecx, eax
xor ecx, 50529027
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k3, ecx
mov ecx, eax
xor ecx, 67372036
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k4, ecx
mov ecx, eax
xor ecx, 84215045
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k5, ecx
mov ecx, eax
xor ecx, 101058054
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k6, ecx
mov ecx, eax
xor ecx, 117901063
mov edx, ecx
shr edx, 1
or ecx, edx
shr edx, 1
or ecx, edx
and ecx, 0x01010101
xor ecx, 0x01010101
imul ecx, ecx, 0x01020408
shr ecx, 24
kmovw k7, ecx
vpbroadcastq ymm16, qword ptr [rdi+10776]
vpbroadcastq ymm17, qword ptr [rdi+9752]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12824]
vpbroadcastq ymm17 {{k1}}, qword ptr [rdi+11800]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10008]
vpbroadcastq ymm17 {{k2}}, qword ptr [rdi+9496]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10520]
vpbroadcastq ymm17 {{k3}}, qword ptr [rdi+10264]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8216]
vpbroadcastq ymm17 {{k4}}, qword ptr [rdi+7960]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11032]
vpbroadcastq ymm17 {{k5}}, qword ptr [rdi+7704]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11544]
vpbroadcastq ymm17 {{k6}}, qword ptr [rdi+8728]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8472]
vpbroadcastq ymm17 {{k7}}, qword ptr [rdi+8984]
vmovdqu64 ymmword ptr [rdi+6144], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10808]
vpbroadcastq ymm18, qword ptr [rdi+9784]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12856]
vpbroadcastq ymm18 {{k1}}, qword ptr [rdi+11832]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10040]
vpbroadcastq ymm18 {{k2}}, qword ptr [rdi+9528]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10552]
vpbroadcastq ymm18 {{k3}}, qword ptr [rdi+10296]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8248]
vpbroadcastq ymm18 {{k4}}, qword ptr [rdi+7992]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11064]
vpbroadcastq ymm18 {{k5}}, qword ptr [rdi+7736]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11576]
vpbroadcastq ymm18 {{k6}}, qword ptr [rdi+8760]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8504]
vpbroadcastq ymm18 {{k7}}, qword ptr [rdi+9016]
vmovdqu64 ymmword ptr [rdi+6176], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10840]
vpbroadcastq ymm19, qword ptr [rdi+9816]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12888]
vpbroadcastq ymm19 {{k1}}, qword ptr [rdi+11864]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10072]
vpbroadcastq ymm19 {{k2}}, qword ptr [rdi+9560]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10584]
vpbroadcastq ymm19 {{k3}}, qword ptr [rdi+10328]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8280]
vpbroadcastq ymm19 {{k4}}, qword ptr [rdi+8024]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11096]
vpbroadcastq ymm19 {{k5}}, qword ptr [rdi+7768]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11608]
vpbroadcastq ymm19 {{k6}}, qword ptr [rdi+8792]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8536]
vpbroadcastq ymm19 {{k7}}, qword ptr [rdi+9048]
vmovdqu64 ymmword ptr [rdi+6208], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10872]
vpbroadcastq ymm20, qword ptr [rdi+9848]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12920]
vpbroadcastq ymm20 {{k1}}, qword ptr [rdi+11896]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10104]
vpbroadcastq ymm20 {{k2}}, qword ptr [rdi+9592]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10616]
vpbroadcastq ymm20 {{k3}}, qword ptr [rdi+10360]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8312]
vpbroadcastq ymm20 {{k4}}, qword ptr [rdi+8056]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11128]
vpbroadcastq ymm20 {{k5}}, qword ptr [rdi+7800]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11640]
vpbroadcastq ymm20 {{k6}}, qword ptr [rdi+8824]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8568]
vpbroadcastq ymm20 {{k7}}, qword ptr [rdi+9080]
vmovdqu64 ymmword ptr [rdi+6240], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10904]
vpbroadcastq ymm21, qword ptr [rdi+9880]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12952]
vpbroadcastq ymm21 {{k1}}, qword ptr [rdi+11928]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10136]
vpbroadcastq ymm21 {{k2}}, qword ptr [rdi+9624]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10648]
vpbroadcastq ymm21 {{k3}}, qword ptr [rdi+10392]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8344]
vpbroadcastq ymm21 {{k4}}, qword ptr [rdi+8088]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11160]
vpbroadcastq ymm21 {{k5}}, qword ptr [rdi+7832]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11672]
vpbroadcastq ymm21 {{k6}}, qword ptr [rdi+8856]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8600]
vpbroadcastq ymm21 {{k7}}, qword ptr [rdi+9112]
vmovdqu64 ymmword ptr [rdi+6272], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10936]
vpbroadcastq ymm22, qword ptr [rdi+9912]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+12984]
vpbroadcastq ymm22 {{k1}}, qword ptr [rdi+11960]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10168]
vpbroadcastq ymm22 {{k2}}, qword ptr [rdi+9656]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10680]
vpbroadcastq ymm22 {{k3}}, qword ptr [rdi+10424]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8376]
vpbroadcastq ymm22 {{k4}}, qword ptr [rdi+8120]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11192]
vpbroadcastq ymm22 {{k5}}, qword ptr [rdi+7864]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11704]
vpbroadcastq ymm22 {{k6}}, qword ptr [rdi+8888]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8632]
vpbroadcastq ymm22 {{k7}}, qword ptr [rdi+9144]
vmovdqu64 ymmword ptr [rdi+6304], ymm16
vpbroadcastq ymm16, qword ptr [rdi+10968]
vpbroadcastq ymm23, qword ptr [rdi+9944]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+13016]
vpbroadcastq ymm23 {{k1}}, qword ptr [rdi+11992]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10200]
vpbroadcastq ymm23 {{k2}}, qword ptr [rdi+9688]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10712]
vpbroadcastq ymm23 {{k3}}, qword ptr [rdi+10456]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8408]
vpbroadcastq ymm23 {{k4}}, qword ptr [rdi+8152]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11224]
vpbroadcastq ymm23 {{k5}}, qword ptr [rdi+7896]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11736]
vpbroadcastq ymm23 {{k6}}, qword ptr [rdi+8920]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8664]
vpbroadcastq ymm23 {{k7}}, qword ptr [rdi+9176]
vmovdqu64 ymmword ptr [rdi+6336], ymm16
vpbroadcastq ymm16, qword ptr [rdi+11000]
vpbroadcastq ymm24, qword ptr [rdi+9976]
vpbroadcastq ymm16 {{k1}}, qword ptr [rdi+13048]
vpbroadcastq ymm24 {{k1}}, qword ptr [rdi+12024]
vpbroadcastq ymm16 {{k2}}, qword ptr [rdi+10232]
vpbroadcastq ymm24 {{k2}}, qword ptr [rdi+9720]
vpbroadcastq ymm16 {{k3}}, qword ptr [rdi+10744]
vpbroadcastq ymm24 {{k3}}, qword ptr [rdi+10488]
vpbroadcastq ymm16 {{k4}}, qword ptr [rdi+8440]
vpbroadcastq ymm24 {{k4}}, qword ptr [rdi+8184]
vpbroadcastq ymm16 {{k5}}, qword ptr [rdi+11256]
vpbroadcastq ymm24 {{k5}}, qword ptr [rdi+7928]
vpbroadcastq ymm16 {{k6}}, qword ptr [rdi+11768]
vpbroadcastq ymm24 {{k6}}, qword ptr [rdi+8952]
vpbroadcastq ymm16 {{k7}}, qword ptr [rdi+8696]
vpbroadcastq ymm24 {{k7}}, qword ptr [rdi+9208]
vmovdqu64 ymmword ptr [rdi+6368], ymm16
mov eax, dword ptr [rdi+rbx+36232]
imul eax, eax, 0x01020408
shr eax, 24
xor eax, 15
kmovw k1, eax
vpbroadcastq ymm30, qword ptr [r10+2464]
vpsubq ymm31, ymm30, ymm17
vmovdqa64 ymm17 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6400], ymm17
vpbroadcastq ymm30, qword ptr [r10+2472]
vpsubq ymm31, ymm30, ymm18
vmovdqa64 ymm18 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6432], ymm18
vpbroadcastq ymm30, qword ptr [r10+2480]
vpsubq ymm31, ymm30, ymm19
vmovdqa64 ymm19 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6464], ymm19
vpbroadcastq ymm30, qword ptr [r10+2488]
vpsubq ymm31, ymm30, ymm20
vmovdqa64 ymm20 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6496], ymm20
vpbroadcastq ymm30, qword ptr [r10+2496]
vpsubq ymm31, ymm30, ymm21
vmovdqa64 ymm21 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6528], ymm21
vpbroadcastq ymm30, qword ptr [r10+2504]
vpsubq ymm31, ymm30, ymm22
vmovdqa64 ymm22 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6560], ymm22
vpbroadcastq ymm30, qword ptr [r10+2512]
vpsubq ymm31, ymm30, ymm23
vmovdqa64 ymm23 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6592], ymm23
vpbroadcastq ymm30, qword ptr [r10+2520]
vpsubq ymm31, ymm30, ymm24
vmovdqa64 ymm24 {{k1}}, ymm31
vmovdqu64 ymmword ptr [rdi+6624], ymm24
vmovdqu64 ymm0, ymmword ptr [rdi+5120]
mov eax, 1
kmovw k1, eax
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+4608]{{1to4}}
mov eax, 2
kmovw k2, eax
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+4616]{{1to4}}
mov eax, 4
kmovw k3, eax
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+4624]{{1to4}}
mov eax, 8
kmovw k4, eax
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+4632]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4256]
vmovdqu64 ymm8, ymmword ptr [rdi+6144]
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+5632]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+5640]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+5648]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+5656]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+4256]
vmovdqu64 ymm1, ymmword ptr [rdi+5152]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+4640]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+4648]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+4656]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+4664]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4288]
vmovdqu64 ymm9, ymmword ptr [rdi+6176]
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+5664]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+5672]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+5680]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+5688]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+4288]
vmovdqu64 ymm2, ymmword ptr [rdi+5184]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+4672]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+4680]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+4688]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+4696]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4320]
vmovdqu64 ymm10, ymmword ptr [rdi+6208]
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+5696]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+5704]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+5712]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+5720]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+4320]
vmovdqu64 ymm3, ymmword ptr [rdi+5216]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+4704]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+4712]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+4720]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+4728]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4352]
vmovdqu64 ymm11, ymmword ptr [rdi+6240]
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+5728]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+5736]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+5744]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+5752]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+4352]
vmovdqu64 ymm4, ymmword ptr [rdi+5248]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+4736]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+4744]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+4752]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+4760]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4384]
vmovdqu64 ymm12, ymmword ptr [rdi+6272]
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+5760]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+5768]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+5776]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+5784]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+4384]
vmovdqu64 ymm5, ymmword ptr [rdi+5280]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+4768]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+4776]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+4784]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+4792]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4416]
vmovdqu64 ymm13, ymmword ptr [rdi+6304]
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+5792]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+5800]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+5808]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+5816]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+4416]
vmovdqu64 ymm6, ymmword ptr [rdi+5312]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+4800]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+4808]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+4816]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+4824]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4448]
vmovdqu64 ymm14, ymmword ptr [rdi+6336]
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+5824]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+5832]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+5840]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+5848]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+4448]
vmovdqu64 ymm7, ymmword ptr [rdi+5344]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+4832]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+4840]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+4848]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+4856]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4480]
vmovdqu64 ymm15, ymmword ptr [rdi+6368]
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+5856]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+5864]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+5872]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+5880]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+4480]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+14080]
vmovdqu64 ymm1, ymmword ptr [rdi+14112]
vmovdqu64 ymm2, ymmword ptr [rdi+14144]
vmovdqu64 ymm3, ymmword ptr [rdi+14176]
vmovdqu64 ymm4, ymmword ptr [rdi+14208]
vmovdqu64 ymm5, ymmword ptr [rdi+14240]
vmovdqu64 ymm6, ymmword ptr [rdi+14272]
vmovdqu64 ymm7, ymmword ptr [rdi+14304]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+14336], ymm0
vmovdqu64 ymmword ptr [rdi+14368], ymm1
vmovdqu64 ymmword ptr [rdi+14400], ymm2
vmovdqu64 ymmword ptr [rdi+14432], ymm3
vmovdqu64 ymmword ptr [rdi+14464], ymm4
vmovdqu64 ymmword ptr [rdi+14496], ymm5
vmovdqu64 ymmword ptr [rdi+14528], ymm6
vmovdqu64 ymmword ptr [rdi+14560], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+14336]
vmovdqu64 ymm8, ymmword ptr [rdi+14080]
vmovdqu64 ymm1, ymmword ptr [rdi+14368]
vmovdqu64 ymm9, ymmword ptr [rdi+14112]
vmovdqu64 ymm2, ymmword ptr [rdi+14400]
vmovdqu64 ymm10, ymmword ptr [rdi+14144]
vmovdqu64 ymm3, ymmword ptr [rdi+14432]
vmovdqu64 ymm11, ymmword ptr [rdi+14176]
vmovdqu64 ymm4, ymmword ptr [rdi+14464]
vmovdqu64 ymm12, ymmword ptr [rdi+14208]
vmovdqu64 ymm5, ymmword ptr [rdi+14496]
vmovdqu64 ymm13, ymmword ptr [rdi+14240]
vmovdqu64 ymm6, ymmword ptr [rdi+14528]
vmovdqu64 ymm14, ymmword ptr [rdi+14272]
vmovdqu64 ymm7, ymmword ptr [rdi+14560]
vmovdqu64 ymm15, ymmword ptr [rdi+14304]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14592], ymm0
vmovdqu64 ymmword ptr [rdi+14624], ymm1
vmovdqu64 ymmword ptr [rdi+14656], ymm2
vmovdqu64 ymmword ptr [rdi+14688], ymm3
vmovdqu64 ymmword ptr [rdi+14720], ymm4
vmovdqu64 ymmword ptr [rdi+14752], ymm5
vmovdqu64 ymmword ptr [rdi+14784], ymm6
vmovdqu64 ymmword ptr [rdi+14816], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+5120]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+4608]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+4616]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+4624]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+4632]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+14336]
vmovdqu64 ymm1, ymmword ptr [rdi+5152]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+4640]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+4648]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+4656]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+4664]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+14368]
vmovdqu64 ymm2, ymmword ptr [rdi+5184]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+4672]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+4680]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+4688]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+4696]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+14400]
vmovdqu64 ymm3, ymmword ptr [rdi+5216]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+4704]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+4712]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+4720]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+4728]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+14432]
vmovdqu64 ymm4, ymmword ptr [rdi+5248]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+4736]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+4744]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+4752]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+4760]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+14464]
vmovdqu64 ymm5, ymmword ptr [rdi+5280]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+4768]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+4776]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+4784]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+4792]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+14496]
vmovdqu64 ymm6, ymmword ptr [rdi+5312]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+4800]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+4808]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+4816]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+4824]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+14528]
vmovdqu64 ymm7, ymmword ptr [rdi+5344]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+4832]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+4840]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+4848]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+4856]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+14560]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14848], ymm0
vmovdqu64 ymmword ptr [rdi+14880], ymm1
vmovdqu64 ymmword ptr [rdi+14912], ymm2
vmovdqu64 ymmword ptr [rdi+14944], ymm3
vmovdqu64 ymmword ptr [rdi+14976], ymm4
vmovdqu64 ymmword ptr [rdi+15008], ymm5
vmovdqu64 ymmword ptr [rdi+15040], ymm6
vmovdqu64 ymmword ptr [rdi+15072], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+5376]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+4864]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+4872]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+4880]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+4888]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4000]
vmovdqu64 ymm8, ymmword ptr [rdi+6144]
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+5632]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+5640]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+5648]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+5656]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+4256]
vmovdqu64 ymm1, ymmword ptr [rdi+5408]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+4896]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+4904]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+4912]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+4920]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4032]
vmovdqu64 ymm9, ymmword ptr [rdi+6176]
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+5664]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+5672]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+5680]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+5688]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+4288]
vmovdqu64 ymm2, ymmword ptr [rdi+5440]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+4928]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+4936]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+4944]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+4952]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4064]
vmovdqu64 ymm10, ymmword ptr [rdi+6208]
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+5696]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+5704]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+5712]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+5720]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+4320]
vmovdqu64 ymm3, ymmword ptr [rdi+5472]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+4960]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+4968]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+4976]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+4984]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4096]
vmovdqu64 ymm11, ymmword ptr [rdi+6240]
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+5728]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+5736]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+5744]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+5752]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+4352]
vmovdqu64 ymm4, ymmword ptr [rdi+5504]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+4992]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+5000]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+5008]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+5016]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4128]
vmovdqu64 ymm12, ymmword ptr [rdi+6272]
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+5760]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+5768]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+5776]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+5784]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+4384]
vmovdqu64 ymm5, ymmword ptr [rdi+5536]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+5024]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+5032]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+5040]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+5048]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4160]
vmovdqu64 ymm13, ymmword ptr [rdi+6304]
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+5792]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+5800]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+5808]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+5816]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+4416]
vmovdqu64 ymm6, ymmword ptr [rdi+5568]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+5056]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+5064]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+5072]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+5080]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4192]
vmovdqu64 ymm14, ymmword ptr [rdi+6336]
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+5824]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+5832]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+5840]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+5848]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+4448]
vmovdqu64 ymm7, ymmword ptr [rdi+5600]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+5088]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+5096]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+5104]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+5112]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4224]
vmovdqu64 ymm15, ymmword ptr [rdi+6368]
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+5856]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+5864]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+5872]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+5880]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+4480]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+15104], ymm0
vmovdqu64 ymmword ptr [rdi+15136], ymm1
vmovdqu64 ymmword ptr [rdi+15168], ymm2
vmovdqu64 ymmword ptr [rdi+15200], ymm3
vmovdqu64 ymmword ptr [rdi+15232], ymm4
vmovdqu64 ymmword ptr [rdi+15264], ymm5
vmovdqu64 ymmword ptr [rdi+15296], ymm6
vmovdqu64 ymmword ptr [rdi+15328], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+15104]
vmovdqu64 ymm1, ymmword ptr [rdi+15136]
vmovdqu64 ymm2, ymmword ptr [rdi+15168]
vmovdqu64 ymm3, ymmword ptr [rdi+15200]
vmovdqu64 ymm4, ymmword ptr [rdi+15232]
vmovdqu64 ymm5, ymmword ptr [rdi+15264]
vmovdqu64 ymm6, ymmword ptr [rdi+15296]
vmovdqu64 ymm7, ymmword ptr [rdi+15328]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+15360], ymm0
vmovdqu64 ymmword ptr [rdi+15392], ymm1
vmovdqu64 ymmword ptr [rdi+15424], ymm2
vmovdqu64 ymmword ptr [rdi+15456], ymm3
vmovdqu64 ymmword ptr [rdi+15488], ymm4
vmovdqu64 ymmword ptr [rdi+15520], ymm5
vmovdqu64 ymmword ptr [rdi+15552], ymm6
vmovdqu64 ymmword ptr [rdi+15584], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15360]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14848]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14848]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14848]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15392]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14880]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14880]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14880]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15424]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14912]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14912]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14912]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15456]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14944]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14944]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14944]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15488]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14976]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14976]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14976]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15520]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15008]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15008]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15008]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15552]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15040]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15040]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15040]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15584]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15072]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15072]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15072]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+15616], ymm0
vmovdqu64 ymmword ptr [rdi+15648], ymm1
vmovdqu64 ymmword ptr [rdi+15680], ymm2
vmovdqu64 ymmword ptr [rdi+15712], ymm3
vmovdqu64 ymmword ptr [rdi+15744], ymm4
vmovdqu64 ymmword ptr [rdi+15776], ymm5
vmovdqu64 ymmword ptr [rdi+15808], ymm6
vmovdqu64 ymmword ptr [rdi+15840], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15368]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15368]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14856]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14856]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14856]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15400]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15400]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14888]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14888]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14888]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15432]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15432]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14920]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14920]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14920]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15464]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15464]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14952]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14952]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14952]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15496]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15496]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14984]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14984]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14984]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15528]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15528]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15016]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15016]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15016]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15560]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15560]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15048]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15048]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15048]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15592]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15592]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15080]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15080]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15080]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+15872], ymm0
vmovdqu64 ymmword ptr [rdi+15904], ymm1
vmovdqu64 ymmword ptr [rdi+15936], ymm2
vmovdqu64 ymmword ptr [rdi+15968], ymm3
vmovdqu64 ymmword ptr [rdi+16000], ymm4
vmovdqu64 ymmword ptr [rdi+16032], ymm5
vmovdqu64 ymmword ptr [rdi+16064], ymm6
vmovdqu64 ymmword ptr [rdi+16096], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15376]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15376]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14864]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14864]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14864]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15408]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15408]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14896]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14896]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14896]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15440]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15440]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14928]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14928]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14928]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15472]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15472]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14960]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14960]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14960]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15504]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15504]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14992]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14992]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14992]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15536]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15536]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15024]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15024]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15024]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15568]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15568]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15056]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15056]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15056]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15600]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15600]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15088]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15088]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15088]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+16128], ymm0
vmovdqu64 ymmword ptr [rdi+16160], ymm1
vmovdqu64 ymmword ptr [rdi+16192], ymm2
vmovdqu64 ymmword ptr [rdi+16224], ymm3
vmovdqu64 ymmword ptr [rdi+16256], ymm4
vmovdqu64 ymmword ptr [rdi+16288], ymm5
vmovdqu64 ymmword ptr [rdi+16320], ymm6
vmovdqu64 ymmword ptr [rdi+16352], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15384]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15384]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14872]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14872]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14872]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15416]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15416]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14904]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14904]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14904]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15448]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15448]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14936]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14936]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14936]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15480]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15480]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14968]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14968]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14968]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15512]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15512]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15000]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15000]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15000]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15544]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15544]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15032]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15032]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15032]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15576]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15576]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15064]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15064]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15064]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15608]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15608]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15096]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15096]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15096]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+16384], ymm0
vmovdqu64 ymmword ptr [rdi+16416], ymm1
vmovdqu64 ymmword ptr [rdi+16448], ymm2
vmovdqu64 ymmword ptr [rdi+16480], ymm3
vmovdqu64 ymmword ptr [rdi+16512], ymm4
vmovdqu64 ymmword ptr [rdi+16544], ymm5
vmovdqu64 ymmword ptr [rdi+16576], ymm6
vmovdqu64 ymmword ptr [rdi+16608], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+15104]
vpbroadcastq ymm8 {{k2}} {{z}}, qword ptr [rdi+15872]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+15616]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+16128]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+16384]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+15136]
vpbroadcastq ymm9 {{k2}} {{z}}, qword ptr [rdi+15904]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+15648]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+16160]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+16416]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+15168]
vpbroadcastq ymm10 {{k2}} {{z}}, qword ptr [rdi+15936]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+15680]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+16192]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+16448]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+15200]
vpbroadcastq ymm11 {{k2}} {{z}}, qword ptr [rdi+15968]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+15712]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+16224]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+16480]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+15232]
vpbroadcastq ymm12 {{k2}} {{z}}, qword ptr [rdi+16000]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+15744]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+16256]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+16512]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+15264]
vpbroadcastq ymm13 {{k2}} {{z}}, qword ptr [rdi+16032]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+15776]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+16288]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+16544]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+15296]
vpbroadcastq ymm14 {{k2}} {{z}}, qword ptr [rdi+16064]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+15808]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+16320]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+16576]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+15328]
vpbroadcastq ymm15 {{k2}} {{z}}, qword ptr [rdi+16096]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+15840]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+16352]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+16608]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+15104], ymm0
vmovdqu64 ymmword ptr [rdi+15136], ymm1
vmovdqu64 ymmword ptr [rdi+15168], ymm2
vmovdqu64 ymmword ptr [rdi+15200], ymm3
vmovdqu64 ymmword ptr [rdi+15232], ymm4
vmovdqu64 ymmword ptr [rdi+15264], ymm5
vmovdqu64 ymmword ptr [rdi+15296], ymm6
vmovdqu64 ymmword ptr [rdi+15328], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+5376]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+4864]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+4872]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+4880]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+4888]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+14592]
vmovdqu64 ymm1, ymmword ptr [rdi+5408]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+4896]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+4904]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+4912]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+4920]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+14624]
vmovdqu64 ymm2, ymmword ptr [rdi+5440]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+4928]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+4936]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+4944]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+4952]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+14656]
vmovdqu64 ymm3, ymmword ptr [rdi+5472]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+4960]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+4968]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+4976]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+4984]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+14688]
vmovdqu64 ymm4, ymmword ptr [rdi+5504]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+4992]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+5000]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+5008]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+5016]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+14720]
vmovdqu64 ymm5, ymmword ptr [rdi+5536]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+5024]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+5032]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+5040]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+5048]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+14752]
vmovdqu64 ymm6, ymmword ptr [rdi+5568]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+5056]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+5064]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+5072]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+5080]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+14784]
vmovdqu64 ymm7, ymmword ptr [rdi+5600]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+5088]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+5096]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+5104]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+5112]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+14816]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+15616], ymm0
vmovdqu64 ymmword ptr [rdi+15648], ymm1
vmovdqu64 ymmword ptr [rdi+15680], ymm2
vmovdqu64 ymmword ptr [rdi+15712], ymm3
vmovdqu64 ymmword ptr [rdi+15744], ymm4
vmovdqu64 ymmword ptr [rdi+15776], ymm5
vmovdqu64 ymmword ptr [rdi+15808], ymm6
vmovdqu64 ymmword ptr [rdi+15840], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+6144]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+5632]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+5640]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+5648]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+5656]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+14336]
vmovdqu64 ymm1, ymmword ptr [rdi+6176]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+5664]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+5672]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+5680]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+5688]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+14368]
vmovdqu64 ymm2, ymmword ptr [rdi+6208]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+5696]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+5704]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+5712]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+5720]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+14400]
vmovdqu64 ymm3, ymmword ptr [rdi+6240]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+5728]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+5736]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+5744]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+5752]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+14432]
vmovdqu64 ymm4, ymmword ptr [rdi+6272]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+5760]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+5768]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+5776]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+5784]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+14464]
vmovdqu64 ymm5, ymmword ptr [rdi+6304]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+5792]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+5800]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+5808]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+5816]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+14496]
vmovdqu64 ymm6, ymmword ptr [rdi+6336]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+5824]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+5832]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+5840]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+5848]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+14528]
vmovdqu64 ymm7, ymmword ptr [rdi+6368]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+5856]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+5864]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+5872]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+5880]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+14560]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14336], ymm0
vmovdqu64 ymmword ptr [rdi+14368], ymm1
vmovdqu64 ymmword ptr [rdi+14400], ymm2
vmovdqu64 ymmword ptr [rdi+14432], ymm3
vmovdqu64 ymmword ptr [rdi+14464], ymm4
vmovdqu64 ymmword ptr [rdi+14496], ymm5
vmovdqu64 ymmword ptr [rdi+14528], ymm6
vmovdqu64 ymmword ptr [rdi+14560], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+6400]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+5888]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+5896]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+5904]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+5912]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4000]
vmovdqu64 ymm8, ymmword ptr [rdi+5120]
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+4608]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+4616]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+4624]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+4632]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+4256]
vmovdqu64 ymm1, ymmword ptr [rdi+6432]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+5920]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+5928]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+5936]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+5944]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4032]
vmovdqu64 ymm9, ymmword ptr [rdi+5152]
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+4640]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+4648]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+4656]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+4664]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+4288]
vmovdqu64 ymm2, ymmword ptr [rdi+6464]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+5952]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+5960]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+5968]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+5976]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4064]
vmovdqu64 ymm10, ymmword ptr [rdi+5184]
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+4672]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+4680]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+4688]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+4696]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+4320]
vmovdqu64 ymm3, ymmword ptr [rdi+6496]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+5984]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+5992]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+6000]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+6008]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4096]
vmovdqu64 ymm11, ymmword ptr [rdi+5216]
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+4704]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+4712]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+4720]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+4728]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+4352]
vmovdqu64 ymm4, ymmword ptr [rdi+6528]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+6016]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+6024]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+6032]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+6040]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4128]
vmovdqu64 ymm12, ymmword ptr [rdi+5248]
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+4736]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+4744]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+4752]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+4760]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+4384]
vmovdqu64 ymm5, ymmword ptr [rdi+6560]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+6048]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+6056]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+6064]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+6072]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4160]
vmovdqu64 ymm13, ymmword ptr [rdi+5280]
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+4768]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+4776]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+4784]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+4792]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+4416]
vmovdqu64 ymm6, ymmword ptr [rdi+6592]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+6080]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+6088]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+6096]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+6104]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4192]
vmovdqu64 ymm14, ymmword ptr [rdi+5312]
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+4800]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+4808]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+4816]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+4824]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+4448]
vmovdqu64 ymm7, ymmword ptr [rdi+6624]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+6112]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+6120]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+6128]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+6136]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4224]
vmovdqu64 ymm15, ymmword ptr [rdi+5344]
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+4832]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+4840]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+4848]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+4856]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+4480]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+15872], ymm0
vmovdqu64 ymmword ptr [rdi+15904], ymm1
vmovdqu64 ymmword ptr [rdi+15936], ymm2
vmovdqu64 ymmword ptr [rdi+15968], ymm3
vmovdqu64 ymmword ptr [rdi+16000], ymm4
vmovdqu64 ymmword ptr [rdi+16032], ymm5
vmovdqu64 ymmword ptr [rdi+16064], ymm6
vmovdqu64 ymmword ptr [rdi+16096], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+15872]
vmovdqu64 ymm1, ymmword ptr [rdi+15904]
vmovdqu64 ymm2, ymmword ptr [rdi+15936]
vmovdqu64 ymm3, ymmword ptr [rdi+15968]
vmovdqu64 ymm4, ymmword ptr [rdi+16000]
vmovdqu64 ymm5, ymmword ptr [rdi+16032]
vmovdqu64 ymm6, ymmword ptr [rdi+16064]
vmovdqu64 ymm7, ymmword ptr [rdi+16096]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+16128], ymm0
vmovdqu64 ymmword ptr [rdi+16160], ymm1
vmovdqu64 ymmword ptr [rdi+16192], ymm2
vmovdqu64 ymmword ptr [rdi+16224], ymm3
vmovdqu64 ymmword ptr [rdi+16256], ymm4
vmovdqu64 ymmword ptr [rdi+16288], ymm5
vmovdqu64 ymmword ptr [rdi+16320], ymm6
vmovdqu64 ymmword ptr [rdi+16352], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16128]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16128]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16160]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16160]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16192]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16192]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16224]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16224]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16256]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16256]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16288]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16288]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16320]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16320]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16352]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16352]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14560]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+16384], ymm0
vmovdqu64 ymmword ptr [rdi+16416], ymm1
vmovdqu64 ymmword ptr [rdi+16448], ymm2
vmovdqu64 ymmword ptr [rdi+16480], ymm3
vmovdqu64 ymmword ptr [rdi+16512], ymm4
vmovdqu64 ymmword ptr [rdi+16544], ymm5
vmovdqu64 ymmword ptr [rdi+16576], ymm6
vmovdqu64 ymmword ptr [rdi+16608], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16136]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16136]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14344]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14344]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14344]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16168]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16168]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14376]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14376]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14376]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16200]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16200]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14408]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14408]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14408]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16232]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16232]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14440]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14440]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14440]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16264]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16264]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14472]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14472]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14472]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16296]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16296]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14504]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14504]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14504]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16328]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16328]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14536]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14536]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14536]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16360]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16360]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14568]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14568]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14568]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+16640], ymm0
vmovdqu64 ymmword ptr [rdi+16672], ymm1
vmovdqu64 ymmword ptr [rdi+16704], ymm2
vmovdqu64 ymmword ptr [rdi+16736], ymm3
vmovdqu64 ymmword ptr [rdi+16768], ymm4
vmovdqu64 ymmword ptr [rdi+16800], ymm5
vmovdqu64 ymmword ptr [rdi+16832], ymm6
vmovdqu64 ymmword ptr [rdi+16864], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16144]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16144]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16176]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16176]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16208]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16208]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16240]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16240]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16272]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16272]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16304]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16304]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16336]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16336]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16368]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16368]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14576]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+16896], ymm0
vmovdqu64 ymmword ptr [rdi+16928], ymm1
vmovdqu64 ymmword ptr [rdi+16960], ymm2
vmovdqu64 ymmword ptr [rdi+16992], ymm3
vmovdqu64 ymmword ptr [rdi+17024], ymm4
vmovdqu64 ymmword ptr [rdi+17056], ymm5
vmovdqu64 ymmword ptr [rdi+17088], ymm6
vmovdqu64 ymmword ptr [rdi+17120], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16152]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16152]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14360]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16184]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16184]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14392]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16216]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16216]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14424]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16248]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16248]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14456]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16280]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16280]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14488]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16312]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16312]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14520]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16344]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16344]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14552]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16376]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16376]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14584]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+17152], ymm0
vmovdqu64 ymmword ptr [rdi+17184], ymm1
vmovdqu64 ymmword ptr [rdi+17216], ymm2
vmovdqu64 ymmword ptr [rdi+17248], ymm3
vmovdqu64 ymmword ptr [rdi+17280], ymm4
vmovdqu64 ymmword ptr [rdi+17312], ymm5
vmovdqu64 ymmword ptr [rdi+17344], ymm6
vmovdqu64 ymmword ptr [rdi+17376], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+15872]
vpbroadcastq ymm8 {{k4}} {{z}}, qword ptr [rdi+17152]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+16384]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+16640]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+16896]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+15904]
vpbroadcastq ymm9 {{k4}} {{z}}, qword ptr [rdi+17184]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+16416]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+16672]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+16928]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+15936]
vpbroadcastq ymm10 {{k4}} {{z}}, qword ptr [rdi+17216]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+16448]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+16704]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+16960]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+15968]
vpbroadcastq ymm11 {{k4}} {{z}}, qword ptr [rdi+17248]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+16480]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+16736]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+16992]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+16000]
vpbroadcastq ymm12 {{k4}} {{z}}, qword ptr [rdi+17280]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+16512]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+16768]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+17024]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+16032]
vpbroadcastq ymm13 {{k4}} {{z}}, qword ptr [rdi+17312]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+16544]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+16800]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+17056]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+16064]
vpbroadcastq ymm14 {{k4}} {{z}}, qword ptr [rdi+17344]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+16576]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+16832]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+17088]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+16096]
vpbroadcastq ymm15 {{k4}} {{z}}, qword ptr [rdi+17376]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+16608]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+16864]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+17120]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+15872], ymm0
vmovdqu64 ymmword ptr [rdi+15904], ymm1
vmovdqu64 ymmword ptr [rdi+15936], ymm2
vmovdqu64 ymmword ptr [rdi+15968], ymm3
vmovdqu64 ymmword ptr [rdi+16000], ymm4
vmovdqu64 ymmword ptr [rdi+16032], ymm5
vmovdqu64 ymmword ptr [rdi+16064], ymm6
vmovdqu64 ymmword ptr [rdi+16096], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+6400]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+5888]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+5896]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+5904]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+5912]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+14592]
vmovdqu64 ymm1, ymmword ptr [rdi+6432]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+5920]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+5928]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+5936]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+5944]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+14624]
vmovdqu64 ymm2, ymmword ptr [rdi+6464]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+5952]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+5960]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+5968]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+5976]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+14656]
vmovdqu64 ymm3, ymmword ptr [rdi+6496]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+5984]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+5992]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+6000]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+6008]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+14688]
vmovdqu64 ymm4, ymmword ptr [rdi+6528]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+6016]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+6024]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+6032]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+6040]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+14720]
vmovdqu64 ymm5, ymmword ptr [rdi+6560]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+6048]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+6056]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+6064]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+6072]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+14752]
vmovdqu64 ymm6, ymmword ptr [rdi+6592]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+6080]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+6088]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+6096]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+6104]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+14784]
vmovdqu64 ymm7, ymmword ptr [rdi+6624]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+6112]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+6120]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+6128]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+6136]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+14816]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14592], ymm0
vmovdqu64 ymmword ptr [rdi+14624], ymm1
vmovdqu64 ymmword ptr [rdi+14656], ymm2
vmovdqu64 ymmword ptr [rdi+14688], ymm3
vmovdqu64 ymmword ptr [rdi+14720], ymm4
vmovdqu64 ymmword ptr [rdi+14752], ymm5
vmovdqu64 ymmword ptr [rdi+14784], ymm6
vmovdqu64 ymmword ptr [rdi+14816], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16128]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16128]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15360]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14848]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14848]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16160]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16160]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15392]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14880]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14880]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16192]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16192]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15424]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14912]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14912]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16224]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16224]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15456]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14944]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14944]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16256]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16256]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15488]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14976]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14976]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16288]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16288]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15520]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15008]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15008]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16320]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16320]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15552]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15040]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15040]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16352]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16352]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15584]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15072]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15072]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+16384], ymm0
vmovdqu64 ymmword ptr [rdi+16416], ymm1
vmovdqu64 ymmword ptr [rdi+16448], ymm2
vmovdqu64 ymmword ptr [rdi+16480], ymm3
vmovdqu64 ymmword ptr [rdi+16512], ymm4
vmovdqu64 ymmword ptr [rdi+16544], ymm5
vmovdqu64 ymmword ptr [rdi+16576], ymm6
vmovdqu64 ymmword ptr [rdi+16608], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16128]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16128]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15360]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14848]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14848]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16160]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16160]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15392]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14880]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14880]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16192]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16192]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15424]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14912]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14912]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16224]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16224]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15456]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14944]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14944]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16256]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16256]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15488]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14976]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14976]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16288]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16288]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15520]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15008]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15008]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16320]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16320]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15552]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15040]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15040]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16352]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16352]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15584]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15072]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15072]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+16640], ymm0
vmovdqu64 ymmword ptr [rdi+16672], ymm1
vmovdqu64 ymmword ptr [rdi+16704], ymm2
vmovdqu64 ymmword ptr [rdi+16736], ymm3
vmovdqu64 ymmword ptr [rdi+16768], ymm4
vmovdqu64 ymmword ptr [rdi+16800], ymm5
vmovdqu64 ymmword ptr [rdi+16832], ymm6
vmovdqu64 ymmword ptr [rdi+16864], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16136]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16136]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14344]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14344]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15368]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15368]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14856]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14856]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16168]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16168]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14376]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14376]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15400]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15400]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14888]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14888]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16200]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16200]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14408]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14408]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15432]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15432]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14920]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14920]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16232]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16232]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14440]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14440]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15464]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15464]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14952]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14952]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16264]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16264]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14472]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14472]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15496]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15496]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14984]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14984]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16296]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16296]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14504]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14504]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15528]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15528]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15016]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15016]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16328]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16328]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14536]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14536]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15560]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15560]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15048]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15048]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16360]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16360]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14568]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14568]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15592]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15592]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15080]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15080]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+16896], ymm0
vmovdqu64 ymmword ptr [rdi+16928], ymm1
vmovdqu64 ymmword ptr [rdi+16960], ymm2
vmovdqu64 ymmword ptr [rdi+16992], ymm3
vmovdqu64 ymmword ptr [rdi+17024], ymm4
vmovdqu64 ymmword ptr [rdi+17056], ymm5
vmovdqu64 ymmword ptr [rdi+17088], ymm6
vmovdqu64 ymmword ptr [rdi+17120], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16136]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16136]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14344]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14344]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15368]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15368]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14856]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14856]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16168]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16168]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14376]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14376]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15400]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15400]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14888]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14888]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16200]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16200]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14408]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14408]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15432]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15432]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14920]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14920]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16232]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16232]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14440]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14440]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15464]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15464]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14952]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14952]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16264]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16264]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14472]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14472]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15496]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15496]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14984]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14984]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16296]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16296]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14504]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14504]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15528]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15528]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15016]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15016]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16328]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16328]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14536]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14536]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15560]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15560]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15048]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15048]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16360]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16360]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14568]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14568]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15592]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15592]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15080]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15080]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+17152], ymm0
vmovdqu64 ymmword ptr [rdi+17184], ymm1
vmovdqu64 ymmword ptr [rdi+17216], ymm2
vmovdqu64 ymmword ptr [rdi+17248], ymm3
vmovdqu64 ymmword ptr [rdi+17280], ymm4
vmovdqu64 ymmword ptr [rdi+17312], ymm5
vmovdqu64 ymmword ptr [rdi+17344], ymm6
vmovdqu64 ymmword ptr [rdi+17376], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16144]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16144]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15376]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15376]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14864]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14864]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16176]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16176]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15408]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15408]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14896]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14896]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16208]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16208]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15440]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15440]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14928]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14928]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16240]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16240]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15472]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15472]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14960]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14960]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16272]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16272]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15504]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15504]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14992]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14992]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16304]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16304]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15536]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15536]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15024]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15024]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16336]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16336]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15568]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15568]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15056]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15056]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16368]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16368]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15600]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15600]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15088]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15088]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+17408], ymm0
vmovdqu64 ymmword ptr [rdi+17440], ymm1
vmovdqu64 ymmword ptr [rdi+17472], ymm2
vmovdqu64 ymmword ptr [rdi+17504], ymm3
vmovdqu64 ymmword ptr [rdi+17536], ymm4
vmovdqu64 ymmword ptr [rdi+17568], ymm5
vmovdqu64 ymmword ptr [rdi+17600], ymm6
vmovdqu64 ymmword ptr [rdi+17632], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16144]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16144]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15376]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15376]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14864]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14864]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16176]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16176]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15408]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15408]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14896]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14896]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16208]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16208]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15440]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15440]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14928]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14928]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16240]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16240]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15472]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15472]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14960]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14960]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16272]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16272]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15504]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15504]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14992]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14992]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16304]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16304]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15536]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15536]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15024]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15024]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16336]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16336]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15568]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15568]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15056]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15056]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16368]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16368]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15600]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15600]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15088]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15088]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+17664], ymm0
vmovdqu64 ymmword ptr [rdi+17696], ymm1
vmovdqu64 ymmword ptr [rdi+17728], ymm2
vmovdqu64 ymmword ptr [rdi+17760], ymm3
vmovdqu64 ymmword ptr [rdi+17792], ymm4
vmovdqu64 ymmword ptr [rdi+17824], ymm5
vmovdqu64 ymmword ptr [rdi+17856], ymm6
vmovdqu64 ymmword ptr [rdi+17888], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16152]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16152]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15384]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15384]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14872]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14872]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16184]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16184]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15416]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15416]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14904]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14904]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16216]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16216]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15448]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15448]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14936]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14936]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16248]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16248]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15480]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15480]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14968]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14968]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16280]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16280]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15512]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15512]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15000]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15000]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16312]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16312]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15544]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15544]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15032]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15032]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16344]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16344]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15576]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15576]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15064]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15064]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16376]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16376]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15608]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15608]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15096]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15096]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+17920], ymm0
vmovdqu64 ymmword ptr [rdi+17952], ymm1
vmovdqu64 ymmword ptr [rdi+17984], ymm2
vmovdqu64 ymmword ptr [rdi+18016], ymm3
vmovdqu64 ymmword ptr [rdi+18048], ymm4
vmovdqu64 ymmword ptr [rdi+18080], ymm5
vmovdqu64 ymmword ptr [rdi+18112], ymm6
vmovdqu64 ymmword ptr [rdi+18144], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16152]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16152]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15384]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15384]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14872]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14872]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16184]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16184]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15416]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15416]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14904]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14904]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16216]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16216]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15448]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15448]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14936]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14936]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16248]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16248]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15480]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15480]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14968]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14968]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16280]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16280]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15512]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15512]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15000]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15000]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16312]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16312]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15544]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15544]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15032]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15032]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16344]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16344]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15576]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15576]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15064]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15064]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16376]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16376]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15608]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15608]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15096]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15096]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+18176], ymm0
vmovdqu64 ymmword ptr [rdi+18208], ymm1
vmovdqu64 ymmword ptr [rdi+18240], ymm2
vmovdqu64 ymmword ptr [rdi+18272], ymm3
vmovdqu64 ymmword ptr [rdi+18304], ymm4
vmovdqu64 ymmword ptr [rdi+18336], ymm5
vmovdqu64 ymmword ptr [rdi+18368], ymm6
vmovdqu64 ymmword ptr [rdi+18400], ymm7
vpbroadcastq ymm0 {{k4}} {{z}}, qword ptr [rdi+17920]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16384]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+16896]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+17408]{{1to4}}
vpbroadcastq ymm8 {{k4}} {{z}}, qword ptr [rdi+18176]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+16640]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+17152]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+17664]{{1to4}}
vpbroadcastq ymm1 {{k4}} {{z}}, qword ptr [rdi+17952]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16416]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+16928]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+17440]{{1to4}}
vpbroadcastq ymm9 {{k4}} {{z}}, qword ptr [rdi+18208]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+16672]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+17184]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+17696]{{1to4}}
vpbroadcastq ymm2 {{k4}} {{z}}, qword ptr [rdi+17984]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16448]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+16960]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+17472]{{1to4}}
vpbroadcastq ymm10 {{k4}} {{z}}, qword ptr [rdi+18240]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+16704]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+17216]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+17728]{{1to4}}
vpbroadcastq ymm3 {{k4}} {{z}}, qword ptr [rdi+18016]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16480]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+16992]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+17504]{{1to4}}
vpbroadcastq ymm11 {{k4}} {{z}}, qword ptr [rdi+18272]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+16736]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+17248]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+17760]{{1to4}}
vpbroadcastq ymm4 {{k4}} {{z}}, qword ptr [rdi+18048]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16512]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+17024]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+17536]{{1to4}}
vpbroadcastq ymm12 {{k4}} {{z}}, qword ptr [rdi+18304]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+16768]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+17280]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+17792]{{1to4}}
vpbroadcastq ymm5 {{k4}} {{z}}, qword ptr [rdi+18080]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16544]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+17056]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+17568]{{1to4}}
vpbroadcastq ymm13 {{k4}} {{z}}, qword ptr [rdi+18336]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+16800]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+17312]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+17824]{{1to4}}
vpbroadcastq ymm6 {{k4}} {{z}}, qword ptr [rdi+18112]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16576]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+17088]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+17600]{{1to4}}
vpbroadcastq ymm14 {{k4}} {{z}}, qword ptr [rdi+18368]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+16832]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+17344]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+17856]{{1to4}}
vpbroadcastq ymm7 {{k4}} {{z}}, qword ptr [rdi+18144]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16608]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+17120]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+17632]{{1to4}}
vpbroadcastq ymm15 {{k4}} {{z}}, qword ptr [rdi+18400]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+16864]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+17376]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+17888]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+16384], ymm0
vmovdqu64 ymmword ptr [rdi+16416], ymm1
vmovdqu64 ymmword ptr [rdi+16448], ymm2
vmovdqu64 ymmword ptr [rdi+16480], ymm3
vmovdqu64 ymmword ptr [rdi+16512], ymm4
vmovdqu64 ymmword ptr [rdi+16544], ymm5
vmovdqu64 ymmword ptr [rdi+16576], ymm6
vmovdqu64 ymmword ptr [rdi+16608], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+16384]
vmovdqu64 ymm8, ymmword ptr [rdi+14848]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+16128]{{1to4}}
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm8 {{k1}}, ymm8, qword ptr [rdi+15360]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+16136]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+14344]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+15368]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+16144]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+14352]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+15376]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+16152]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+14360]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+15384]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+4000]
vmovdqu64 ymm1, ymmword ptr [rdi+16416]
vmovdqu64 ymm9, ymmword ptr [rdi+14880]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+16160]{{1to4}}
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm9 {{k1}}, ymm9, qword ptr [rdi+15392]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+16168]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+14376]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+15400]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+16176]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+14384]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+15408]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+16184]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+14392]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+15416]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+4032]
vmovdqu64 ymm2, ymmword ptr [rdi+16448]
vmovdqu64 ymm10, ymmword ptr [rdi+14912]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+16192]{{1to4}}
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm10 {{k1}}, ymm10, qword ptr [rdi+15424]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+16200]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+14408]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+15432]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+16208]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+14416]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+15440]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+16216]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+14424]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+15448]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+4064]
vmovdqu64 ymm3, ymmword ptr [rdi+16480]
vmovdqu64 ymm11, ymmword ptr [rdi+14944]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+16224]{{1to4}}
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm11 {{k1}}, ymm11, qword ptr [rdi+15456]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+16232]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+14440]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+15464]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+16240]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+14448]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+15472]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+16248]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+14456]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+15480]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+4096]
vmovdqu64 ymm4, ymmword ptr [rdi+16512]
vmovdqu64 ymm12, ymmword ptr [rdi+14976]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+16256]{{1to4}}
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm12 {{k1}}, ymm12, qword ptr [rdi+15488]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+16264]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+14472]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+15496]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+16272]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+14480]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+15504]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+16280]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+14488]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+15512]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+4128]
vmovdqu64 ymm5, ymmword ptr [rdi+16544]
vmovdqu64 ymm13, ymmword ptr [rdi+15008]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+16288]{{1to4}}
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm13 {{k1}}, ymm13, qword ptr [rdi+15520]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+16296]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+14504]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+15528]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+16304]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+14512]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+15536]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+16312]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+14520]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+15544]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+4160]
vmovdqu64 ymm6, ymmword ptr [rdi+16576]
vmovdqu64 ymm14, ymmword ptr [rdi+15040]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+16320]{{1to4}}
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm14 {{k1}}, ymm14, qword ptr [rdi+15552]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+16328]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+14536]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+15560]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+16336]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+14544]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+15568]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+16344]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+14552]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+15576]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+4192]
vmovdqu64 ymm7, ymmword ptr [rdi+16608]
vmovdqu64 ymm15, ymmword ptr [rdi+15072]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+16352]{{1to4}}
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm15 {{k1}}, ymm15, qword ptr [rdi+15584]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+16360]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+14568]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+15592]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+16368]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+14576]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+15600]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+16376]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+14584]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+15608]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+4224]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+16640], ymm0
vmovdqu64 ymmword ptr [rdi+16672], ymm1
vmovdqu64 ymmword ptr [rdi+16704], ymm2
vmovdqu64 ymmword ptr [rdi+16736], ymm3
vmovdqu64 ymmword ptr [rdi+16768], ymm4
vmovdqu64 ymmword ptr [rdi+16800], ymm5
vmovdqu64 ymmword ptr [rdi+16832], ymm6
vmovdqu64 ymmword ptr [rdi+16864], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+16128]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14848]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+15368]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14856]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14344]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+15376]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14864]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+15384]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+14872]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+14360]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4000]
vmovdqu64 ymm8, ymmword ptr [rdi+16384]
vmovdqu64 ymm1, ymmword ptr [rdi+16160]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14880]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+15400]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14888]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14376]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+15408]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14896]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+15416]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+14904]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+14392]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4032]
vmovdqu64 ymm9, ymmword ptr [rdi+16416]
vmovdqu64 ymm2, ymmword ptr [rdi+16192]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14912]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+15432]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14920]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14408]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+15440]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14928]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+15448]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+14936]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+14424]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4064]
vmovdqu64 ymm10, ymmword ptr [rdi+16448]
vmovdqu64 ymm3, ymmword ptr [rdi+16224]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14944]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+15464]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14952]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14440]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+15472]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14960]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+15480]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+14968]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+14456]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4096]
vmovdqu64 ymm11, ymmword ptr [rdi+16480]
vmovdqu64 ymm4, ymmword ptr [rdi+16256]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14976]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+15496]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14984]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14472]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+15504]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14992]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+15512]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+15000]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+14488]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4128]
vmovdqu64 ymm12, ymmword ptr [rdi+16512]
vmovdqu64 ymm5, ymmword ptr [rdi+16288]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15008]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+15528]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+15016]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14504]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+15536]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+15024]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+15544]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+15032]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+14520]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4160]
vmovdqu64 ymm13, ymmword ptr [rdi+16544]
vmovdqu64 ymm6, ymmword ptr [rdi+16320]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15040]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+15560]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+15048]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14536]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+15568]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+15056]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+15576]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+15064]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+14552]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4192]
vmovdqu64 ymm14, ymmword ptr [rdi+16576]
vmovdqu64 ymm7, ymmword ptr [rdi+16352]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15072]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+15592]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+15080]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14568]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+15600]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+15088]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+15608]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+15096]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+14584]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4224]
vmovdqu64 ymm15, ymmword ptr [rdi+16608]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+16384], ymm0
vmovdqu64 ymmword ptr [rdi+16416], ymm1
vmovdqu64 ymmword ptr [rdi+16448], ymm2
vmovdqu64 ymmword ptr [rdi+16480], ymm3
vmovdqu64 ymmword ptr [rdi+16512], ymm4
vmovdqu64 ymmword ptr [rdi+16544], ymm5
vmovdqu64 ymmword ptr [rdi+16576], ymm6
vmovdqu64 ymmword ptr [rdi+16608], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+14592]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15872]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15104]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15616]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+15880]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+15112]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+15624]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+15888]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+15120]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+15632]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+15896]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+15128]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+15640]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4000]
vmovdqu64 ymm1, ymmword ptr [rdi+14624]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15904]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15136]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15648]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+15912]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+15144]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+15656]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+15920]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+15152]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+15664]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+15928]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+15160]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+15672]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4032]
vmovdqu64 ymm2, ymmword ptr [rdi+14656]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15936]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15168]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15680]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+15944]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+15176]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+15688]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+15952]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+15184]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+15696]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+15960]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+15192]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+15704]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4064]
vmovdqu64 ymm3, ymmword ptr [rdi+14688]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15968]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15200]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15712]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+15976]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+15208]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+15720]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+15984]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+15216]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+15728]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+15992]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+15224]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+15736]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4096]
vmovdqu64 ymm4, ymmword ptr [rdi+14720]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16000]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15232]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15744]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+16008]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+15240]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+15752]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+16016]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+15248]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+15760]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+16024]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+15256]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+15768]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4128]
vmovdqu64 ymm5, ymmword ptr [rdi+14752]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16032]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15264]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15776]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+16040]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+15272]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+15784]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+16048]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+15280]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+15792]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+16056]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+15288]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+15800]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4160]
vmovdqu64 ymm6, ymmword ptr [rdi+14784]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16064]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15296]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15808]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+16072]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+15304]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+15816]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+16080]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+15312]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+15824]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+16088]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+15320]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+15832]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4192]
vmovdqu64 ymm7, ymmword ptr [rdi+14816]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16096]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15328]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15840]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+16104]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+15336]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+15848]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+16112]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+15344]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+15856]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+16120]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+15352]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+15864]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4224]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+16896], ymm0
vmovdqu64 ymmword ptr [rdi+16928], ymm1
vmovdqu64 ymmword ptr [rdi+16960], ymm2
vmovdqu64 ymmword ptr [rdi+16992], ymm3
vmovdqu64 ymmword ptr [rdi+17024], ymm4
vmovdqu64 ymmword ptr [rdi+17056], ymm5
vmovdqu64 ymmword ptr [rdi+17088], ymm6
vmovdqu64 ymmword ptr [rdi+17120], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16896]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16896]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16384]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16384]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16384]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16928]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16928]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16416]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16416]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16416]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16960]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16960]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16448]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16448]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16448]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16992]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16992]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16480]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16480]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16480]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+17024]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+17024]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16512]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16512]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16512]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+17056]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+17056]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16544]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16544]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16544]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+17088]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+17088]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16576]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16576]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16576]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+17120]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+17120]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16608]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16608]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16608]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+17152], ymm0
vmovdqu64 ymmword ptr [rdi+17184], ymm1
vmovdqu64 ymmword ptr [rdi+17216], ymm2
vmovdqu64 ymmword ptr [rdi+17248], ymm3
vmovdqu64 ymmword ptr [rdi+17280], ymm4
vmovdqu64 ymmword ptr [rdi+17312], ymm5
vmovdqu64 ymmword ptr [rdi+17344], ymm6
vmovdqu64 ymmword ptr [rdi+17376], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16904]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16904]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16392]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16392]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16392]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16936]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16936]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16424]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16424]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16424]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16968]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16968]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16456]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16456]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16456]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+17000]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+17000]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16488]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16488]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16488]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+17032]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+17032]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16520]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16520]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16520]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+17064]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+17064]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16552]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16552]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16552]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+17096]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+17096]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16584]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16584]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16584]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+17128]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+17128]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16616]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16616]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16616]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+17408], ymm0
vmovdqu64 ymmword ptr [rdi+17440], ymm1
vmovdqu64 ymmword ptr [rdi+17472], ymm2
vmovdqu64 ymmword ptr [rdi+17504], ymm3
vmovdqu64 ymmword ptr [rdi+17536], ymm4
vmovdqu64 ymmword ptr [rdi+17568], ymm5
vmovdqu64 ymmword ptr [rdi+17600], ymm6
vmovdqu64 ymmword ptr [rdi+17632], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16912]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16912]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16400]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16400]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16400]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16944]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16944]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16432]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16432]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16432]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16976]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16976]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16464]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16464]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16464]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+17008]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+17008]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16496]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16496]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16496]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+17040]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+17040]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16528]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16528]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16528]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+17072]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+17072]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16560]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16560]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16560]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+17104]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+17104]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16592]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16592]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16592]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+17136]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+17136]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16624]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16624]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16624]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+17664], ymm0
vmovdqu64 ymmword ptr [rdi+17696], ymm1
vmovdqu64 ymmword ptr [rdi+17728], ymm2
vmovdqu64 ymmword ptr [rdi+17760], ymm3
vmovdqu64 ymmword ptr [rdi+17792], ymm4
vmovdqu64 ymmword ptr [rdi+17824], ymm5
vmovdqu64 ymmword ptr [rdi+17856], ymm6
vmovdqu64 ymmword ptr [rdi+17888], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16920]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16920]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16408]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16408]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16408]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16952]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16952]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16440]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16440]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16440]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16984]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16984]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16472]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16472]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16472]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+17016]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+17016]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16504]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16504]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16504]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+17048]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+17048]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16536]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16536]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16536]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+17080]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+17080]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16568]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16568]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16568]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+17112]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+17112]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16600]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16600]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16600]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+17144]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+17144]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16632]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16632]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16632]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+17920], ymm0
vmovdqu64 ymmword ptr [rdi+17952], ymm1
vmovdqu64 ymmword ptr [rdi+17984], ymm2
vmovdqu64 ymmword ptr [rdi+18016], ymm3
vmovdqu64 ymmword ptr [rdi+18048], ymm4
vmovdqu64 ymmword ptr [rdi+18080], ymm5
vmovdqu64 ymmword ptr [rdi+18112], ymm6
vmovdqu64 ymmword ptr [rdi+18144], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+14592]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15872]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15104]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15616]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+15880]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+15112]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+15624]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+15888]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+15120]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+15632]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+15896]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+15128]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+15640]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4000]
vpbroadcastq ymm8 {{k4}} {{z}}, qword ptr [rdi+17920]
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+17152]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+17408]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+17664]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+14624]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15904]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15136]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15648]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+15912]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+15144]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+15656]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+15920]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+15152]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+15664]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+15928]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+15160]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+15672]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4032]
vpbroadcastq ymm9 {{k4}} {{z}}, qword ptr [rdi+17952]
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+17184]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+17440]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+17696]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+14656]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15936]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15168]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15680]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+15944]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+15176]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+15688]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+15952]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+15184]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+15696]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+15960]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+15192]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+15704]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4064]
vpbroadcastq ymm10 {{k4}} {{z}}, qword ptr [rdi+17984]
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+17216]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+17472]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+17728]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+14688]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15968]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15200]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15712]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+15976]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+15208]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+15720]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+15984]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+15216]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+15728]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+15992]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+15224]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+15736]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4096]
vpbroadcastq ymm11 {{k4}} {{z}}, qword ptr [rdi+18016]
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+17248]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+17504]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+17760]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+14720]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16000]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15232]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15744]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+16008]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+15240]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+15752]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+16016]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+15248]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+15760]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+16024]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+15256]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+15768]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4128]
vpbroadcastq ymm12 {{k4}} {{z}}, qword ptr [rdi+18048]
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+17280]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+17536]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+17792]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+14752]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16032]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15264]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15776]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+16040]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+15272]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+15784]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+16048]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+15280]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+15792]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+16056]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+15288]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+15800]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4160]
vpbroadcastq ymm13 {{k4}} {{z}}, qword ptr [rdi+18080]
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+17312]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+17568]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+17824]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+14784]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16064]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15296]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15808]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+16072]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+15304]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+15816]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+16080]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+15312]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+15824]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+16088]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+15320]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+15832]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4192]
vpbroadcastq ymm14 {{k4}} {{z}}, qword ptr [rdi+18112]
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+17344]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+17600]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+17856]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+14816]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16096]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15328]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15840]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+16104]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+15336]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+15848]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+16112]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+15344]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+15856]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+16120]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+15352]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+15864]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4224]
vpbroadcastq ymm15 {{k4}} {{z}}, qword ptr [rdi+18144]
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+17376]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+17632]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+17888]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+17152], ymm0
vmovdqu64 ymmword ptr [rdi+17184], ymm1
vmovdqu64 ymmword ptr [rdi+17216], ymm2
vmovdqu64 ymmword ptr [rdi+17248], ymm3
vmovdqu64 ymmword ptr [rdi+17280], ymm4
vmovdqu64 ymmword ptr [rdi+17312], ymm5
vmovdqu64 ymmword ptr [rdi+17344], ymm6
vmovdqu64 ymmword ptr [rdi+17376], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+14592]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15104]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15616]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15872]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+15112]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+15624]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+15880]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+15120]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+15632]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+15888]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+15128]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+15640]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+15896]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+16640]
vmovdqu64 ymm1, ymmword ptr [rdi+14624]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15136]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15648]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15904]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+15144]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+15656]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+15912]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+15152]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+15664]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+15920]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+15160]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+15672]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+15928]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+16672]
vmovdqu64 ymm2, ymmword ptr [rdi+14656]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15168]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15680]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15936]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+15176]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+15688]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+15944]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+15184]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+15696]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+15952]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+15192]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+15704]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+15960]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+16704]
vmovdqu64 ymm3, ymmword ptr [rdi+14688]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15200]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15712]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15968]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+15208]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+15720]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+15976]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+15216]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+15728]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+15984]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+15224]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+15736]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+15992]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+16736]
vmovdqu64 ymm4, ymmword ptr [rdi+14720]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15232]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15744]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16000]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+15240]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+15752]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+16008]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+15248]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+15760]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+16016]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+15256]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+15768]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+16024]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+16768]
vmovdqu64 ymm5, ymmword ptr [rdi+14752]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15264]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15776]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16032]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+15272]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+15784]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+16040]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+15280]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+15792]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+16048]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+15288]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+15800]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+16056]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+16800]
vmovdqu64 ymm6, ymmword ptr [rdi+14784]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15296]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15808]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16064]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+15304]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+15816]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+16072]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+15312]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+15824]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+16080]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+15320]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+15832]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+16088]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+16832]
vmovdqu64 ymm7, ymmword ptr [rdi+14816]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15328]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15840]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16096]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+15336]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+15848]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+16104]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+15344]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+15856]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+16112]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+15352]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+15864]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+16120]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+16864]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14592], ymm0
vmovdqu64 ymmword ptr [rdi+14624], ymm1
vmovdqu64 ymmword ptr [rdi+14656], ymm2
vmovdqu64 ymmword ptr [rdi+14688], ymm3
vmovdqu64 ymmword ptr [rdi+14720], ymm4
vmovdqu64 ymmword ptr [rdi+14752], ymm5
vmovdqu64 ymmword ptr [rdi+14784], ymm6
vmovdqu64 ymmword ptr [rdi+14816], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16128]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16128]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15360]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14848]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14848]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16160]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16160]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15392]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14880]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14880]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16192]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16192]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15424]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14912]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14912]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16224]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16224]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15456]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14944]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14944]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16256]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16256]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15488]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14976]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14976]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16288]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16288]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15520]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15008]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15008]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16320]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16320]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15552]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15040]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15040]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16352]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16352]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15584]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15072]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15072]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+15104], ymm0
vmovdqu64 ymmword ptr [rdi+15136], ymm1
vmovdqu64 ymmword ptr [rdi+15168], ymm2
vmovdqu64 ymmword ptr [rdi+15200], ymm3
vmovdqu64 ymmword ptr [rdi+15232], ymm4
vmovdqu64 ymmword ptr [rdi+15264], ymm5
vmovdqu64 ymmword ptr [rdi+15296], ymm6
vmovdqu64 ymmword ptr [rdi+15328], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16136]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16136]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14344]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14344]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15368]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15368]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14856]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14856]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16168]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16168]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14376]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14376]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15400]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15400]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14888]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14888]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16200]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16200]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14408]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14408]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15432]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15432]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14920]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14920]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16232]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16232]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14440]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14440]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15464]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15464]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14952]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14952]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16264]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16264]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14472]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14472]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15496]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15496]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14984]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14984]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16296]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16296]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14504]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14504]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15528]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15528]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15016]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15016]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16328]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16328]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14536]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14536]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15560]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15560]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15048]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15048]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16360]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16360]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14568]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14568]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15592]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15592]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15080]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15080]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+15616], ymm0
vmovdqu64 ymmword ptr [rdi+15648], ymm1
vmovdqu64 ymmword ptr [rdi+15680], ymm2
vmovdqu64 ymmword ptr [rdi+15712], ymm3
vmovdqu64 ymmword ptr [rdi+15744], ymm4
vmovdqu64 ymmword ptr [rdi+15776], ymm5
vmovdqu64 ymmword ptr [rdi+15808], ymm6
vmovdqu64 ymmword ptr [rdi+15840], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16144]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16144]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15376]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15376]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14864]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14864]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16176]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16176]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15408]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15408]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14896]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14896]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16208]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16208]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15440]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15440]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14928]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14928]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16240]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16240]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15472]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15472]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14960]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14960]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16272]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16272]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15504]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15504]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14992]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14992]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16304]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16304]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15536]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15536]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15024]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15024]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16336]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16336]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15568]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15568]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15056]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15056]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16368]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16368]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15600]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15600]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15088]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15088]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+15872], ymm0
vmovdqu64 ymmword ptr [rdi+15904], ymm1
vmovdqu64 ymmword ptr [rdi+15936], ymm2
vmovdqu64 ymmword ptr [rdi+15968], ymm3
vmovdqu64 ymmword ptr [rdi+16000], ymm4
vmovdqu64 ymmword ptr [rdi+16032], ymm5
vmovdqu64 ymmword ptr [rdi+16064], ymm6
vmovdqu64 ymmword ptr [rdi+16096], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16152]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+16152]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+14360]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15384]{{1to4}}
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+15384]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14872]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14872]{{1to4}}
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16184]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+16184]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+14392]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15416]{{1to4}}
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+15416]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14904]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14904]{{1to4}}
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16216]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+16216]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+14424]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15448]{{1to4}}
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+15448]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14936]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14936]{{1to4}}
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16248]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+16248]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+14456]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15480]{{1to4}}
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+15480]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14968]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14968]{{1to4}}
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16280]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+16280]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+14488]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15512]{{1to4}}
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+15512]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15000]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15000]{{1to4}}
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16312]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+16312]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+14520]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15544]{{1to4}}
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+15544]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15032]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15032]{{1to4}}
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16344]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+16344]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+14552]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15576]{{1to4}}
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+15576]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15064]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15064]{{1to4}}
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16376]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+16376]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+14584]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15608]{{1to4}}
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+15608]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15096]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15096]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+14336], ymm0
vmovdqu64 ymmword ptr [rdi+14368], ymm1
vmovdqu64 ymmword ptr [rdi+14400], ymm2
vmovdqu64 ymmword ptr [rdi+14432], ymm3
vmovdqu64 ymmword ptr [rdi+14464], ymm4
vmovdqu64 ymmword ptr [rdi+14496], ymm5
vmovdqu64 ymmword ptr [rdi+14528], ymm6
vmovdqu64 ymmword ptr [rdi+14560], ymm7
vpbroadcastq ymm0 {{k3}} {{z}}, qword ptr [rdi+15872]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+15104]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+15616]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vmovdqu64 ymm8, ymmword ptr [rdi+14080]
vpbroadcastq ymm1 {{k3}} {{z}}, qword ptr [rdi+15904]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+15136]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+15648]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vmovdqu64 ymm9, ymmword ptr [rdi+14112]
vpbroadcastq ymm2 {{k3}} {{z}}, qword ptr [rdi+15936]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+15168]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+15680]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vmovdqu64 ymm10, ymmword ptr [rdi+14144]
vpbroadcastq ymm3 {{k3}} {{z}}, qword ptr [rdi+15968]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+15200]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+15712]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vmovdqu64 ymm11, ymmword ptr [rdi+14176]
vpbroadcastq ymm4 {{k3}} {{z}}, qword ptr [rdi+16000]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+15232]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+15744]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vmovdqu64 ymm12, ymmword ptr [rdi+14208]
vpbroadcastq ymm5 {{k3}} {{z}}, qword ptr [rdi+16032]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+15264]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+15776]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vmovdqu64 ymm13, ymmword ptr [rdi+14240]
vpbroadcastq ymm6 {{k3}} {{z}}, qword ptr [rdi+16064]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+15296]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+15808]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vmovdqu64 ymm14, ymmword ptr [rdi+14272]
vpbroadcastq ymm7 {{k3}} {{z}}, qword ptr [rdi+16096]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+15328]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+15840]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vmovdqu64 ymm15, ymmword ptr [rdi+14304]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+14080]
vmovdqu64 ymm8, ymmword ptr [rdi+9216]
vmovdqu64 ymm1, ymmword ptr [rdi+14112]
vmovdqu64 ymm9, ymmword ptr [rdi+9248]
vmovdqu64 ymm2, ymmword ptr [rdi+14144]
vmovdqu64 ymm10, ymmword ptr [rdi+9280]
vmovdqu64 ymm3, ymmword ptr [rdi+14176]
vmovdqu64 ymm11, ymmword ptr [rdi+9312]
vmovdqu64 ymm4, ymmword ptr [rdi+14208]
vmovdqu64 ymm12, ymmword ptr [rdi+9344]
vmovdqu64 ymm5, ymmword ptr [rdi+14240]
vmovdqu64 ymm13, ymmword ptr [rdi+9376]
vmovdqu64 ymm6, ymmword ptr [rdi+14272]
vmovdqu64 ymm14, ymmword ptr [rdi+9408]
vmovdqu64 ymm7, ymmword ptr [rdi+14304]
vmovdqu64 ymm15, ymmword ptr [rdi+9440]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+14080]
vmovdqu64 ymm1, ymmword ptr [rdi+14112]
vmovdqu64 ymm2, ymmword ptr [rdi+14144]
vmovdqu64 ymm3, ymmword ptr [rdi+14176]
vmovdqu64 ymm4, ymmword ptr [rdi+14208]
vmovdqu64 ymm5, ymmword ptr [rdi+14240]
vmovdqu64 ymm6, ymmword ptr [rdi+14272]
vmovdqu64 ymm7, ymmword ptr [rdi+14304]
call {vg_p384_proto_sqrk}
vmovdqu64 ymmword ptr [rdi+14336], ymm0
vmovdqu64 ymmword ptr [rdi+14368], ymm1
vmovdqu64 ymmword ptr [rdi+14400], ymm2
vmovdqu64 ymmword ptr [rdi+14432], ymm3
vmovdqu64 ymmword ptr [rdi+14464], ymm4
vmovdqu64 ymmword ptr [rdi+14496], ymm5
vmovdqu64 ymmword ptr [rdi+14528], ymm6
vmovdqu64 ymmword ptr [rdi+14560], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+14336]
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14088]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14088]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+14104]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+14104]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+14368]
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14120]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14120]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+14136]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+14136]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+14400]
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14152]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14152]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+14168]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+14168]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+14432]
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14184]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14184]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+14200]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+14200]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+14464]
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14216]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14216]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+14232]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+14232]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+14496]
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14248]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14248]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+14264]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+14264]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+14528]
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14280]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14280]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+14296]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+14296]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+14560]
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14312]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14312]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+14328]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+14328]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14848], ymm0
vmovdqu64 ymmword ptr [rdi+14880], ymm1
vmovdqu64 ymmword ptr [rdi+14912], ymm2
vmovdqu64 ymmword ptr [rdi+14944], ymm3
vmovdqu64 ymmword ptr [rdi+14976], ymm4
vmovdqu64 ymmword ptr [rdi+15008], ymm5
vmovdqu64 ymmword ptr [rdi+15040], ymm6
vmovdqu64 ymmword ptr [rdi+15072], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+16896]
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+16384]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+16392]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+16400]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+16408]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+16928]
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+16416]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+16424]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+16432]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+16440]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+16960]
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+16448]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+16456]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+16464]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+16472]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+16992]
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+16480]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+16488]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+16496]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+16504]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+17024]
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+16512]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+16520]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+16528]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+16536]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+17056]
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+16544]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+16552]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+16560]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+16568]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+17088]
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+16576]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+16584]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+16592]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+16600]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+17120]
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+16608]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+16616]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+16624]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+16632]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+15104], ymm0
vmovdqu64 ymmword ptr [rdi+15136], ymm1
vmovdqu64 ymmword ptr [rdi+15168], ymm2
vmovdqu64 ymmword ptr [rdi+15200], ymm3
vmovdqu64 ymmword ptr [rdi+15232], ymm4
vmovdqu64 ymmword ptr [rdi+15264], ymm5
vmovdqu64 ymmword ptr [rdi+15296], ymm6
vmovdqu64 ymmword ptr [rdi+15328], ymm7
vmovdqu64 ymm0, ymmword ptr [rdi+17152]
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14592]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14600]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+14608]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+14616]{{1to4}}
vmovdqu64 ymm1, ymmword ptr [rdi+17184]
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14624]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14632]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+14640]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+14648]{{1to4}}
vmovdqu64 ymm2, ymmword ptr [rdi+17216]
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14656]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14664]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+14672]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+14680]{{1to4}}
vmovdqu64 ymm3, ymmword ptr [rdi+17248]
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14688]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14696]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+14704]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+14712]{{1to4}}
vmovdqu64 ymm4, ymmword ptr [rdi+17280]
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14720]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14728]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+14736]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+14744]{{1to4}}
vmovdqu64 ymm5, ymmword ptr [rdi+17312]
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+14752]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14760]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+14768]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+14776]{{1to4}}
vmovdqu64 ymm6, ymmword ptr [rdi+17344]
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+14784]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14792]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+14800]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+14808]{{1to4}}
vmovdqu64 ymm7, ymmword ptr [rdi+17376]
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+14816]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14824]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+14832]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+14840]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+14592], ymm0
vmovdqu64 ymmword ptr [rdi+14624], ymm1
vmovdqu64 ymmword ptr [rdi+14656], ymm2
vmovdqu64 ymmword ptr [rdi+14688], ymm3
vmovdqu64 ymmword ptr [rdi+14720], ymm4
vmovdqu64 ymmword ptr [rdi+14752], ymm5
vmovdqu64 ymmword ptr [rdi+14784], ymm6
vmovdqu64 ymmword ptr [rdi+14816], ymm7
mov rax, qword ptr [rdi+15104]
mov qword ptr [rdi+6656], rax
mov rax, qword ptr [rdi+15136]
mov qword ptr [rdi+6688], rax
mov rax, qword ptr [rdi+15168]
mov qword ptr [rdi+6720], rax
mov rax, qword ptr [rdi+15200]
mov qword ptr [rdi+6752], rax
mov rax, qword ptr [rdi+15232]
mov qword ptr [rdi+6784], rax
mov rax, qword ptr [rdi+15264]
mov qword ptr [rdi+6816], rax
mov rax, qword ptr [rdi+15296]
mov qword ptr [rdi+6848], rax
mov rax, qword ptr [rdi+15328]
mov qword ptr [rdi+6880], rax
mov rax, qword ptr [rdi+14592]
mov qword ptr [rdi+6664], rax
mov rax, qword ptr [rdi+14624]
mov qword ptr [rdi+6696], rax
mov rax, qword ptr [rdi+14656]
mov qword ptr [rdi+6728], rax
mov rax, qword ptr [rdi+14688]
mov qword ptr [rdi+6760], rax
mov rax, qword ptr [rdi+14720]
mov qword ptr [rdi+6792], rax
mov rax, qword ptr [rdi+14752]
mov qword ptr [rdi+6824], rax
mov rax, qword ptr [rdi+14784]
mov qword ptr [rdi+6856], rax
mov rax, qword ptr [rdi+14816]
mov qword ptr [rdi+6888], rax
mov rax, qword ptr [rdi+14080]
mov qword ptr [rdi+6672], rax
mov rax, qword ptr [rdi+14112]
mov qword ptr [rdi+6704], rax
mov rax, qword ptr [rdi+14144]
mov qword ptr [rdi+6736], rax
mov rax, qword ptr [rdi+14176]
mov qword ptr [rdi+6768], rax
mov rax, qword ptr [rdi+14208]
mov qword ptr [rdi+6800], rax
mov rax, qword ptr [rdi+14240]
mov qword ptr [rdi+6832], rax
mov rax, qword ptr [rdi+14272]
mov qword ptr [rdi+6864], rax
mov rax, qword ptr [rdi+14304]
mov qword ptr [rdi+6896], rax
mov rax, qword ptr [rdi+14336]
mov qword ptr [rdi+6680], rax
mov rax, qword ptr [rdi+14368]
mov qword ptr [rdi+6712], rax
mov rax, qword ptr [rdi+14400]
mov qword ptr [rdi+6744], rax
mov rax, qword ptr [rdi+14432]
mov qword ptr [rdi+6776], rax
mov rax, qword ptr [rdi+14464]
mov qword ptr [rdi+6808], rax
mov rax, qword ptr [rdi+14496]
mov qword ptr [rdi+6840], rax
mov rax, qword ptr [rdi+14528]
mov qword ptr [rdi+6872], rax
mov rax, qword ptr [rdi+14560]
mov qword ptr [rdi+6904], rax
mov rax, qword ptr [rdi+14848]
mov qword ptr [rdi+11264], rax
mov rax, qword ptr [rdi+14880]
mov qword ptr [rdi+11296], rax
mov rax, qword ptr [rdi+14912]
mov qword ptr [rdi+11328], rax
mov rax, qword ptr [rdi+14944]
mov qword ptr [rdi+11360], rax
mov rax, qword ptr [rdi+14976]
mov qword ptr [rdi+11392], rax
mov rax, qword ptr [rdi+15008]
mov qword ptr [rdi+11424], rax
mov rax, qword ptr [rdi+15040]
mov qword ptr [rdi+11456], rax
mov rax, qword ptr [rdi+15072]
mov qword ptr [rdi+11488], rax
mov rax, qword ptr [rdi+15112]
mov qword ptr [rdi+6912], rax
mov rax, qword ptr [rdi+15144]
mov qword ptr [rdi+6944], rax
mov rax, qword ptr [rdi+15176]
mov qword ptr [rdi+6976], rax
mov rax, qword ptr [rdi+15208]
mov qword ptr [rdi+7008], rax
mov rax, qword ptr [rdi+15240]
mov qword ptr [rdi+7040], rax
mov rax, qword ptr [rdi+15272]
mov qword ptr [rdi+7072], rax
mov rax, qword ptr [rdi+15304]
mov qword ptr [rdi+7104], rax
mov rax, qword ptr [rdi+15336]
mov qword ptr [rdi+7136], rax
mov rax, qword ptr [rdi+14600]
mov qword ptr [rdi+6920], rax
mov rax, qword ptr [rdi+14632]
mov qword ptr [rdi+6952], rax
mov rax, qword ptr [rdi+14664]
mov qword ptr [rdi+6984], rax
mov rax, qword ptr [rdi+14696]
mov qword ptr [rdi+7016], rax
mov rax, qword ptr [rdi+14728]
mov qword ptr [rdi+7048], rax
mov rax, qword ptr [rdi+14760]
mov qword ptr [rdi+7080], rax
mov rax, qword ptr [rdi+14792]
mov qword ptr [rdi+7112], rax
mov rax, qword ptr [rdi+14824]
mov qword ptr [rdi+7144], rax
mov rax, qword ptr [rdi+14088]
mov qword ptr [rdi+6928], rax
mov rax, qword ptr [rdi+14120]
mov qword ptr [rdi+6960], rax
mov rax, qword ptr [rdi+14152]
mov qword ptr [rdi+6992], rax
mov rax, qword ptr [rdi+14184]
mov qword ptr [rdi+7024], rax
mov rax, qword ptr [rdi+14216]
mov qword ptr [rdi+7056], rax
mov rax, qword ptr [rdi+14248]
mov qword ptr [rdi+7088], rax
mov rax, qword ptr [rdi+14280]
mov qword ptr [rdi+7120], rax
mov rax, qword ptr [rdi+14312]
mov qword ptr [rdi+7152], rax
mov rax, qword ptr [rdi+14344]
mov qword ptr [rdi+6936], rax
mov rax, qword ptr [rdi+14376]
mov qword ptr [rdi+6968], rax
mov rax, qword ptr [rdi+14408]
mov qword ptr [rdi+7000], rax
mov rax, qword ptr [rdi+14440]
mov qword ptr [rdi+7032], rax
mov rax, qword ptr [rdi+14472]
mov qword ptr [rdi+7064], rax
mov rax, qword ptr [rdi+14504]
mov qword ptr [rdi+7096], rax
mov rax, qword ptr [rdi+14536]
mov qword ptr [rdi+7128], rax
mov rax, qword ptr [rdi+14568]
mov qword ptr [rdi+7160], rax
mov rax, qword ptr [rdi+14856]
mov qword ptr [rdi+12032], rax
mov rax, qword ptr [rdi+14888]
mov qword ptr [rdi+12064], rax
mov rax, qword ptr [rdi+14920]
mov qword ptr [rdi+12096], rax
mov rax, qword ptr [rdi+14952]
mov qword ptr [rdi+12128], rax
mov rax, qword ptr [rdi+14984]
mov qword ptr [rdi+12160], rax
mov rax, qword ptr [rdi+15016]
mov qword ptr [rdi+12192], rax
mov rax, qword ptr [rdi+15048]
mov qword ptr [rdi+12224], rax
mov rax, qword ptr [rdi+15080]
mov qword ptr [rdi+12256], rax
mov rax, qword ptr [rdi+15120]
mov qword ptr [rdi+7168], rax
mov rax, qword ptr [rdi+15152]
mov qword ptr [rdi+7200], rax
mov rax, qword ptr [rdi+15184]
mov qword ptr [rdi+7232], rax
mov rax, qword ptr [rdi+15216]
mov qword ptr [rdi+7264], rax
mov rax, qword ptr [rdi+15248]
mov qword ptr [rdi+7296], rax
mov rax, qword ptr [rdi+15280]
mov qword ptr [rdi+7328], rax
mov rax, qword ptr [rdi+15312]
mov qword ptr [rdi+7360], rax
mov rax, qword ptr [rdi+15344]
mov qword ptr [rdi+7392], rax
mov rax, qword ptr [rdi+14608]
mov qword ptr [rdi+7176], rax
mov rax, qword ptr [rdi+14640]
mov qword ptr [rdi+7208], rax
mov rax, qword ptr [rdi+14672]
mov qword ptr [rdi+7240], rax
mov rax, qword ptr [rdi+14704]
mov qword ptr [rdi+7272], rax
mov rax, qword ptr [rdi+14736]
mov qword ptr [rdi+7304], rax
mov rax, qword ptr [rdi+14768]
mov qword ptr [rdi+7336], rax
mov rax, qword ptr [rdi+14800]
mov qword ptr [rdi+7368], rax
mov rax, qword ptr [rdi+14832]
mov qword ptr [rdi+7400], rax
mov rax, qword ptr [rdi+14096]
mov qword ptr [rdi+7184], rax
mov rax, qword ptr [rdi+14128]
mov qword ptr [rdi+7216], rax
mov rax, qword ptr [rdi+14160]
mov qword ptr [rdi+7248], rax
mov rax, qword ptr [rdi+14192]
mov qword ptr [rdi+7280], rax
mov rax, qword ptr [rdi+14224]
mov qword ptr [rdi+7312], rax
mov rax, qword ptr [rdi+14256]
mov qword ptr [rdi+7344], rax
mov rax, qword ptr [rdi+14288]
mov qword ptr [rdi+7376], rax
mov rax, qword ptr [rdi+14320]
mov qword ptr [rdi+7408], rax
mov rax, qword ptr [rdi+14352]
mov qword ptr [rdi+7192], rax
mov rax, qword ptr [rdi+14384]
mov qword ptr [rdi+7224], rax
mov rax, qword ptr [rdi+14416]
mov qword ptr [rdi+7256], rax
mov rax, qword ptr [rdi+14448]
mov qword ptr [rdi+7288], rax
mov rax, qword ptr [rdi+14480]
mov qword ptr [rdi+7320], rax
mov rax, qword ptr [rdi+14512]
mov qword ptr [rdi+7352], rax
mov rax, qword ptr [rdi+14544]
mov qword ptr [rdi+7384], rax
mov rax, qword ptr [rdi+14576]
mov qword ptr [rdi+7416], rax
mov rax, qword ptr [rdi+14864]
mov qword ptr [rdi+12288], rax
mov rax, qword ptr [rdi+14896]
mov qword ptr [rdi+12320], rax
mov rax, qword ptr [rdi+14928]
mov qword ptr [rdi+12352], rax
mov rax, qword ptr [rdi+14960]
mov qword ptr [rdi+12384], rax
mov rax, qword ptr [rdi+14992]
mov qword ptr [rdi+12416], rax
mov rax, qword ptr [rdi+15024]
mov qword ptr [rdi+12448], rax
mov rax, qword ptr [rdi+15056]
mov qword ptr [rdi+12480], rax
mov rax, qword ptr [rdi+15088]
mov qword ptr [rdi+12512], rax
mov rax, qword ptr [rdi+15128]
mov qword ptr [rdi+7424], rax
mov rax, qword ptr [rdi+15160]
mov qword ptr [rdi+7456], rax
mov rax, qword ptr [rdi+15192]
mov qword ptr [rdi+7488], rax
mov rax, qword ptr [rdi+15224]
mov qword ptr [rdi+7520], rax
mov rax, qword ptr [rdi+15256]
mov qword ptr [rdi+7552], rax
mov rax, qword ptr [rdi+15288]
mov qword ptr [rdi+7584], rax
mov rax, qword ptr [rdi+15320]
mov qword ptr [rdi+7616], rax
mov rax, qword ptr [rdi+15352]
mov qword ptr [rdi+7648], rax
mov rax, qword ptr [rdi+14616]
mov qword ptr [rdi+7432], rax
mov rax, qword ptr [rdi+14648]
mov qword ptr [rdi+7464], rax
mov rax, qword ptr [rdi+14680]
mov qword ptr [rdi+7496], rax
mov rax, qword ptr [rdi+14712]
mov qword ptr [rdi+7528], rax
mov rax, qword ptr [rdi+14744]
mov qword ptr [rdi+7560], rax
mov rax, qword ptr [rdi+14776]
mov qword ptr [rdi+7592], rax
mov rax, qword ptr [rdi+14808]
mov qword ptr [rdi+7624], rax
mov rax, qword ptr [rdi+14840]
mov qword ptr [rdi+7656], rax
mov rax, qword ptr [rdi+14104]
mov qword ptr [rdi+7440], rax
mov rax, qword ptr [rdi+14136]
mov qword ptr [rdi+7472], rax
mov rax, qword ptr [rdi+14168]
mov qword ptr [rdi+7504], rax
mov rax, qword ptr [rdi+14200]
mov qword ptr [rdi+7536], rax
mov rax, qword ptr [rdi+14232]
mov qword ptr [rdi+7568], rax
mov rax, qword ptr [rdi+14264]
mov qword ptr [rdi+7600], rax
mov rax, qword ptr [rdi+14296]
mov qword ptr [rdi+7632], rax
mov rax, qword ptr [rdi+14328]
mov qword ptr [rdi+7664], rax
mov rax, qword ptr [rdi+14360]
mov qword ptr [rdi+7448], rax
mov rax, qword ptr [rdi+14392]
mov qword ptr [rdi+7480], rax
mov rax, qword ptr [rdi+14424]
mov qword ptr [rdi+7512], rax
mov rax, qword ptr [rdi+14456]
mov qword ptr [rdi+7544], rax
mov rax, qword ptr [rdi+14488]
mov qword ptr [rdi+7576], rax
mov rax, qword ptr [rdi+14520]
mov qword ptr [rdi+7608], rax
mov rax, qword ptr [rdi+14552]
mov qword ptr [rdi+7640], rax
mov rax, qword ptr [rdi+14584]
mov qword ptr [rdi+7672], rax
mov rax, qword ptr [rdi+14872]
mov qword ptr [rdi+12544], rax
mov rax, qword ptr [rdi+14904]
mov qword ptr [rdi+12576], rax
mov rax, qword ptr [rdi+14936]
mov qword ptr [rdi+12608], rax
mov rax, qword ptr [rdi+14968]
mov qword ptr [rdi+12640], rax
mov rax, qword ptr [rdi+15000]
mov qword ptr [rdi+12672], rax
mov rax, qword ptr [rdi+15032]
mov qword ptr [rdi+12704], rax
mov rax, qword ptr [rdi+15064]
mov qword ptr [rdi+12736], rax
mov rax, qword ptr [rdi+15096]
mov qword ptr [rdi+12768], rax
cmp ebx, 20
je 105f
mov eax, 7
kmovw k1, eax
vpermq ymm0 {{k1}} {{z}}, ymmword ptr [rdi+13056], 197
mov eax, 4
kmovw k2, eax
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13080]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4768]
vpermq ymm8 {{k1}} {{z}}, ymmword ptr [rdi+13056], 201
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+13080]{{1to4}}
vpermq ymm1 {{k1}} {{z}}, ymmword ptr [rdi+13088], 197
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13112]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4800]
vpermq ymm9 {{k1}} {{z}}, ymmword ptr [rdi+13088], 201
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+13112]{{1to4}}
vpermq ymm2 {{k1}} {{z}}, ymmword ptr [rdi+13120], 197
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13144]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4832]
vpermq ymm10 {{k1}} {{z}}, ymmword ptr [rdi+13120], 201
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+13144]{{1to4}}
vpermq ymm3 {{k1}} {{z}}, ymmword ptr [rdi+13152], 197
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13176]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4864]
vpermq ymm11 {{k1}} {{z}}, ymmword ptr [rdi+13152], 201
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+13176]{{1to4}}
vpermq ymm4 {{k1}} {{z}}, ymmword ptr [rdi+13184], 197
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13208]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4896]
vpermq ymm12 {{k1}} {{z}}, ymmword ptr [rdi+13184], 201
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+13208]{{1to4}}
vpermq ymm5 {{k1}} {{z}}, ymmword ptr [rdi+13216], 197
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13240]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4928]
vpermq ymm13 {{k1}} {{z}}, ymmword ptr [rdi+13216], 201
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+13240]{{1to4}}
vpermq ymm6 {{k1}} {{z}}, ymmword ptr [rdi+13248], 197
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13272]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4960]
vpermq ymm14 {{k1}} {{z}}, ymmword ptr [rdi+13248], 201
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+13272]{{1to4}}
vpermq ymm7 {{k1}} {{z}}, ymmword ptr [rdi+13280], 197
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13304]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4992]
vpermq ymm15 {{k1}} {{z}}, ymmword ptr [rdi+13280], 201
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+13304]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13312], ymm0
vmovdqu64 ymmword ptr [rdi+13344], ymm1
vmovdqu64 ymmword ptr [rdi+13376], ymm2
vmovdqu64 ymmword ptr [rdi+13408], ymm3
vmovdqu64 ymmword ptr [rdi+13440], ymm4
vmovdqu64 ymmword ptr [rdi+13472], ymm5
vmovdqu64 ymmword ptr [rdi+13504], ymm6
vmovdqu64 ymmword ptr [rdi+13536], ymm7
mov eax, 2
kmovw k3, eax
vpbroadcastq ymm0 {{k3}} {{z}}, qword ptr [rdi+13056]
mov eax, 1
kmovw k4, eax
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
mov eax, 8
kmovw k5, eax
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
mov eax, 6
kmovw k6, eax
vpbroadcastq ymm16, qword ptr [rdi+13312]
vpsllq ymm17, ymm16, 2
vpaddq ymm8 {{k6}}, ymm8, ymm17
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpbroadcastq ymm1 {{k3}} {{z}}, qword ptr [rdi+13088]
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+13344]
vpsllq ymm19, ymm18, 2
vpaddq ymm9 {{k6}}, ymm9, ymm19
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpbroadcastq ymm2 {{k3}} {{z}}, qword ptr [rdi+13120]
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+13376]
vpsllq ymm21, ymm20, 2
vpaddq ymm10 {{k6}}, ymm10, ymm21
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpbroadcastq ymm3 {{k3}} {{z}}, qword ptr [rdi+13152]
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+13408]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k6}}, ymm11, ymm23
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpbroadcastq ymm4 {{k3}} {{z}}, qword ptr [rdi+13184]
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+13440]
vpsllq ymm25, ymm24, 2
vpaddq ymm12 {{k6}}, ymm12, ymm25
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpbroadcastq ymm5 {{k3}} {{z}}, qword ptr [rdi+13216]
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+13472]
vpsllq ymm27, ymm26, 2
vpaddq ymm13 {{k6}}, ymm13, ymm27
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpbroadcastq ymm6 {{k3}} {{z}}, qword ptr [rdi+13248]
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+13504]
vpsllq ymm29, ymm28, 2
vpaddq ymm14 {{k6}}, ymm14, ymm29
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpbroadcastq ymm7 {{k3}} {{z}}, qword ptr [rdi+13280]
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+13536]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k6}}, ymm15, ymm31
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13568], ymm0
vmovdqu64 ymmword ptr [rdi+13600], ymm1
vmovdqu64 ymmword ptr [rdi+13632], ymm2
vmovdqu64 ymmword ptr [rdi+13664], ymm3
vmovdqu64 ymmword ptr [rdi+13696], ymm4
vmovdqu64 ymmword ptr [rdi+13728], ymm5
vmovdqu64 ymmword ptr [rdi+13760], ymm6
vmovdqu64 ymmword ptr [rdi+13792], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+13568]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+13600]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+13632]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+13664]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+13696]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+13728]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+13760]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+13792]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13824], ymm0
vmovdqu64 ymmword ptr [rdi+13856], ymm1
vmovdqu64 ymmword ptr [rdi+13888], ymm2
vmovdqu64 ymmword ptr [rdi+13920], ymm3
vmovdqu64 ymmword ptr [rdi+13952], ymm4
vmovdqu64 ymmword ptr [rdi+13984], ymm5
vmovdqu64 ymmword ptr [rdi+14016], ymm6
vmovdqu64 ymmword ptr [rdi+14048], ymm7
mov r11d, 3
107:
mov eax, 3
kmovw k1, eax
vpermq ymm0 {{k1}} {{z}}, ymmword ptr [rdi+13824], 224
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+13584]{{1to4}}
mov eax, 4
kmovw k2, eax
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13568]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13592]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5024]
vpbroadcastq ymm8 {{k2}} {{z}}, qword ptr [rdi+13568]
mov eax, 1
kmovw k3, eax
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13824]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+13584]{{1to4}}
mov eax, 2
kmovw k4, eax
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+13592]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+5280]
vpermq ymm1 {{k1}} {{z}}, ymmword ptr [rdi+13856], 224
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13600]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13624]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5056]
vpbroadcastq ymm9 {{k2}} {{z}}, qword ptr [rdi+13600]
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13856]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+13624]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+5312]
vpermq ymm2 {{k1}} {{z}}, ymmword ptr [rdi+13888], 224
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13632]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13656]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5088]
vpbroadcastq ymm10 {{k2}} {{z}}, qword ptr [rdi+13632]
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13888]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+13656]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+5344]
vpermq ymm3 {{k1}} {{z}}, ymmword ptr [rdi+13920], 224
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13664]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13688]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5120]
vpbroadcastq ymm11 {{k2}} {{z}}, qword ptr [rdi+13664]
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13920]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+13688]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+5376]
vpermq ymm4 {{k1}} {{z}}, ymmword ptr [rdi+13952], 224
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13696]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13720]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5152]
vpbroadcastq ymm12 {{k2}} {{z}}, qword ptr [rdi+13696]
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13952]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+13720]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+5408]
vpermq ymm5 {{k1}} {{z}}, ymmword ptr [rdi+13984], 224
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13728]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13752]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5184]
vpbroadcastq ymm13 {{k2}} {{z}}, qword ptr [rdi+13728]
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13984]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+13752]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+5440]
vpermq ymm6 {{k1}} {{z}}, ymmword ptr [rdi+14016], 224
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13760]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13784]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5216]
vpbroadcastq ymm14 {{k2}} {{z}}, qword ptr [rdi+13760]
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+14016]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+13784]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+5472]
vpermq ymm7 {{k1}} {{z}}, ymmword ptr [rdi+14048], 224
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13792]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13816]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+5248]
vpbroadcastq ymm15 {{k2}} {{z}}, qword ptr [rdi+13792]
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+14048]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+13816]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+5504]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13312], ymm0
vmovdqu64 ymmword ptr [rdi+13344], ymm1
vmovdqu64 ymmword ptr [rdi+13376], ymm2
vmovdqu64 ymmword ptr [rdi+13408], ymm3
vmovdqu64 ymmword ptr [rdi+13440], ymm4
vmovdqu64 ymmword ptr [rdi+13472], ymm5
vmovdqu64 ymmword ptr [rdi+13504], ymm6
vmovdqu64 ymmword ptr [rdi+13536], ymm7
vpbroadcastq ymm0 {{k4}} {{z}}, qword ptr [rdi+13568]
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
mov eax, 8
kmovw k5, eax
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5536]
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
mov eax, 6
kmovw k6, eax
vpbroadcastq ymm16, qword ptr [rdi+13312]
vpsllq ymm17, ymm16, 2
vpaddq ymm8 {{k6}}, ymm8, ymm17
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpbroadcastq ymm1 {{k4}} {{z}}, qword ptr [rdi+13600]
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5568]
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+13344]
vpsllq ymm19, ymm18, 2
vpaddq ymm9 {{k6}}, ymm9, ymm19
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpbroadcastq ymm2 {{k4}} {{z}}, qword ptr [rdi+13632]
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5600]
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+13376]
vpsllq ymm21, ymm20, 2
vpaddq ymm10 {{k6}}, ymm10, ymm21
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpbroadcastq ymm3 {{k4}} {{z}}, qword ptr [rdi+13664]
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5632]
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+13408]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k6}}, ymm11, ymm23
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpbroadcastq ymm4 {{k4}} {{z}}, qword ptr [rdi+13696]
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5664]
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+13440]
vpsllq ymm25, ymm24, 2
vpaddq ymm12 {{k6}}, ymm12, ymm25
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpbroadcastq ymm5 {{k4}} {{z}}, qword ptr [rdi+13728]
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5696]
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+13472]
vpsllq ymm27, ymm26, 2
vpaddq ymm13 {{k6}}, ymm13, ymm27
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpbroadcastq ymm6 {{k4}} {{z}}, qword ptr [rdi+13760]
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5728]
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+13504]
vpsllq ymm29, ymm28, 2
vpaddq ymm14 {{k6}}, ymm14, ymm29
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpbroadcastq ymm7 {{k4}} {{z}}, qword ptr [rdi+13792]
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+5760]
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+13536]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k6}}, ymm15, ymm31
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13568], ymm0
vmovdqu64 ymmword ptr [rdi+13600], ymm1
vmovdqu64 ymmword ptr [rdi+13632], ymm2
vmovdqu64 ymmword ptr [rdi+13664], ymm3
vmovdqu64 ymmword ptr [rdi+13696], ymm4
vmovdqu64 ymmword ptr [rdi+13728], ymm5
vmovdqu64 ymmword ptr [rdi+13760], ymm6
vmovdqu64 ymmword ptr [rdi+13792], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+13568]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+13600]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+13632]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+13664]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+13696]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+13728]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+13760]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+13792]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13824], ymm0
vmovdqu64 ymmword ptr [rdi+13856], ymm1
vmovdqu64 ymmword ptr [rdi+13888], ymm2
vmovdqu64 ymmword ptr [rdi+13920], ymm3
vmovdqu64 ymmword ptr [rdi+13952], ymm4
vmovdqu64 ymmword ptr [rdi+13984], ymm5
vmovdqu64 ymmword ptr [rdi+14016], ymm6
vmovdqu64 ymmword ptr [rdi+14048], ymm7
sub r11d, 1
jnz 107b
mov eax, 4
kmovw k1, eax
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+13824]
mov eax, 1
kmovw k2, eax
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13568]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
mov eax, 2
kmovw k3, eax
vpbroadcastq ymm16, qword ptr [rdi+7424]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k3}}, ymm0, ymm17
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+13584]{{1to4}}
mov eax, 8
kmovw k4, eax
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5792]
mov eax, 10
kmovw k5, eax
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+13568], 236
vpbroadcastq ymm18, qword ptr [rdi+7448]
vpsllq ymm19, ymm18, 2
vpaddq ymm8 {{k2}}, ymm8, ymm19
vpbroadcastq ymm20, qword ptr [rdi+12544]
vpsllq ymm21, ymm20, 2
vpaddq ymm8 {{k1}}, ymm8, ymm21
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+13856]
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13600]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+7456]
vpsllq ymm23, ymm22, 2
vpaddq ymm1 {{k3}}, ymm1, ymm23
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5824]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+13600], 236
vpbroadcastq ymm24, qword ptr [rdi+7480]
vpsllq ymm25, ymm24, 2
vpaddq ymm9 {{k2}}, ymm9, ymm25
vpbroadcastq ymm26, qword ptr [rdi+12576]
vpsllq ymm27, ymm26, 2
vpaddq ymm9 {{k1}}, ymm9, ymm27
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+13888]
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13632]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+7488]
vpsllq ymm29, ymm28, 2
vpaddq ymm2 {{k3}}, ymm2, ymm29
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5856]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+13632], 236
vpbroadcastq ymm30, qword ptr [rdi+7512]
vpsllq ymm31, ymm30, 2
vpaddq ymm10 {{k2}}, ymm10, ymm31
vpbroadcastq ymm16, qword ptr [rdi+12608]
vpsllq ymm17, ymm16, 2
vpaddq ymm10 {{k1}}, ymm10, ymm17
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+13920]
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13664]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+7520]
vpsllq ymm19, ymm18, 2
vpaddq ymm3 {{k3}}, ymm3, ymm19
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5888]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+13664], 236
vpbroadcastq ymm20, qword ptr [rdi+7544]
vpsllq ymm21, ymm20, 2
vpaddq ymm11 {{k2}}, ymm11, ymm21
vpbroadcastq ymm22, qword ptr [rdi+12640]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k1}}, ymm11, ymm23
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+13952]
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13696]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+7552]
vpsllq ymm25, ymm24, 2
vpaddq ymm4 {{k3}}, ymm4, ymm25
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5920]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+13696], 236
vpbroadcastq ymm26, qword ptr [rdi+7576]
vpsllq ymm27, ymm26, 2
vpaddq ymm12 {{k2}}, ymm12, ymm27
vpbroadcastq ymm28, qword ptr [rdi+12672]
vpsllq ymm29, ymm28, 2
vpaddq ymm12 {{k1}}, ymm12, ymm29
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+13984]
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13728]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+7584]
vpsllq ymm31, ymm30, 2
vpaddq ymm5 {{k3}}, ymm5, ymm31
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5952]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+13728], 236
vpbroadcastq ymm16, qword ptr [rdi+7608]
vpsllq ymm17, ymm16, 2
vpaddq ymm13 {{k2}}, ymm13, ymm17
vpbroadcastq ymm18, qword ptr [rdi+12704]
vpsllq ymm19, ymm18, 2
vpaddq ymm13 {{k1}}, ymm13, ymm19
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+14016]
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13760]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+7616]
vpsllq ymm21, ymm20, 2
vpaddq ymm6 {{k3}}, ymm6, ymm21
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5984]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+13760], 236
vpbroadcastq ymm22, qword ptr [rdi+7640]
vpsllq ymm23, ymm22, 2
vpaddq ymm14 {{k2}}, ymm14, ymm23
vpbroadcastq ymm24, qword ptr [rdi+12736]
vpsllq ymm25, ymm24, 2
vpaddq ymm14 {{k1}}, ymm14, ymm25
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+14048]
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13792]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+7648]
vpsllq ymm27, ymm26, 2
vpaddq ymm7 {{k3}}, ymm7, ymm27
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+6016]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+13792], 236
vpbroadcastq ymm28, qword ptr [rdi+7672]
vpsllq ymm29, ymm28, 2
vpaddq ymm15 {{k2}}, ymm15, ymm29
vpbroadcastq ymm30, qword ptr [rdi+12768]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k1}}, ymm15, ymm31
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
vmovdqu64 ymm0 {{k3}} {{z}}, ymmword ptr [rdi+14080]
vpbroadcastq ymm16, qword ptr [rdi+7432]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k2}}, ymm0, ymm17
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+6048]
mov eax, 3
kmovw k6, eax
vpermq ymm8 {{k6}} {{z}}, ymmword ptr [rdi+14080], 231
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+7440]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+7440]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+6048]
vmovdqu64 ymm1 {{k3}} {{z}}, ymmword ptr [rdi+14112]
vpbroadcastq ymm18, qword ptr [rdi+7464]
vpsllq ymm19, ymm18, 2
vpaddq ymm1 {{k2}}, ymm1, ymm19
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+6080]
vpermq ymm9 {{k6}} {{z}}, ymmword ptr [rdi+14112], 231
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+7472]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+7472]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+6080]
vmovdqu64 ymm2 {{k3}} {{z}}, ymmword ptr [rdi+14144]
vpbroadcastq ymm20, qword ptr [rdi+7496]
vpsllq ymm21, ymm20, 2
vpaddq ymm2 {{k2}}, ymm2, ymm21
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+6112]
vpermq ymm10 {{k6}} {{z}}, ymmword ptr [rdi+14144], 231
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+7504]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+7504]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+6112]
vmovdqu64 ymm3 {{k3}} {{z}}, ymmword ptr [rdi+14176]
vpbroadcastq ymm22, qword ptr [rdi+7528]
vpsllq ymm23, ymm22, 2
vpaddq ymm3 {{k2}}, ymm3, ymm23
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+6144]
vpermq ymm11 {{k6}} {{z}}, ymmword ptr [rdi+14176], 231
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+7536]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+7536]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+6144]
vmovdqu64 ymm4 {{k3}} {{z}}, ymmword ptr [rdi+14208]
vpbroadcastq ymm24, qword ptr [rdi+7560]
vpsllq ymm25, ymm24, 2
vpaddq ymm4 {{k2}}, ymm4, ymm25
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+6176]
vpermq ymm12 {{k6}} {{z}}, ymmword ptr [rdi+14208], 231
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+7568]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+7568]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+6176]
vmovdqu64 ymm5 {{k3}} {{z}}, ymmword ptr [rdi+14240]
vpbroadcastq ymm26, qword ptr [rdi+7592]
vpsllq ymm27, ymm26, 2
vpaddq ymm5 {{k2}}, ymm5, ymm27
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+6208]
vpermq ymm13 {{k6}} {{z}}, ymmword ptr [rdi+14240], 231
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+7600]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+7600]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+6208]
vmovdqu64 ymm6 {{k3}} {{z}}, ymmword ptr [rdi+14272]
vpbroadcastq ymm28, qword ptr [rdi+7624]
vpsllq ymm29, ymm28, 2
vpaddq ymm6 {{k2}}, ymm6, ymm29
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+6240]
vpermq ymm14 {{k6}} {{z}}, ymmword ptr [rdi+14272], 231
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+7632]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+7632]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+6240]
vmovdqu64 ymm7 {{k3}} {{z}}, ymmword ptr [rdi+14304]
vpbroadcastq ymm30, qword ptr [rdi+7656]
vpsllq ymm31, ymm30, 2
vpaddq ymm7 {{k2}}, ymm7, ymm31
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+6272]
vpermq ymm15 {{k6}} {{z}}, ymmword ptr [rdi+14304], 231
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+7664]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+7664]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+6272]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14336], ymm0
vmovdqu64 ymmword ptr [rdi+14368], ymm1
vmovdqu64 ymmword ptr [rdi+14400], ymm2
vmovdqu64 ymmword ptr [rdi+14432], ymm3
vmovdqu64 ymmword ptr [rdi+14464], ymm4
vmovdqu64 ymmword ptr [rdi+14496], ymm5
vmovdqu64 ymmword ptr [rdi+14528], ymm6
vmovdqu64 ymmword ptr [rdi+14560], ymm7
mov eax, 6
kmovw k7, eax
vpermq ymm0 {{k7}} {{z}}, ymmword ptr [rdi+14080], 196
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14096]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+3232]
mov eax, 7
kmovw k5, eax
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+14336], 212
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+14088]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+6304]
vpermq ymm1 {{k7}} {{z}}, ymmword ptr [rdi+14112], 196
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14128]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3264]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+14368], 212
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+14120]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+6336]
vpermq ymm2 {{k7}} {{z}}, ymmword ptr [rdi+14144], 196
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14160]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3296]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+14400], 212
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+14152]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+6368]
vpermq ymm3 {{k7}} {{z}}, ymmword ptr [rdi+14176], 196
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14192]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3328]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+14432], 212
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+14184]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+6400]
vpermq ymm4 {{k7}} {{z}}, ymmword ptr [rdi+14208], 196
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14224]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3360]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+14464], 212
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+14216]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+6432]
vpermq ymm5 {{k7}} {{z}}, ymmword ptr [rdi+14240], 196
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14256]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3392]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+14496], 212
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+14248]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+6464]
vpermq ymm6 {{k7}} {{z}}, ymmword ptr [rdi+14272], 196
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14288]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3424]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+14528], 212
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+14280]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+6496]
vpermq ymm7 {{k7}} {{z}}, ymmword ptr [rdi+14304], 196
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14320]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3456]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+14560], 212
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+14312]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+6528]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14592], ymm0
vmovdqu64 ymmword ptr [rdi+14624], ymm1
vmovdqu64 ymmword ptr [rdi+14656], ymm2
vmovdqu64 ymmword ptr [rdi+14688], ymm3
vmovdqu64 ymmword ptr [rdi+14720], ymm4
vmovdqu64 ymmword ptr [rdi+14752], ymm5
vmovdqu64 ymmword ptr [rdi+14784], ymm6
vmovdqu64 ymmword ptr [rdi+14816], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+14616]
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+2976]
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+14592], 245
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+14592]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+14648]
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3008]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+14624], 245
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+14624]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+14680]
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3040]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+14656], 245
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+14656]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+14712]
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3072]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+14688], 245
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+14688]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+14744]
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3104]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+14720], 245
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+14720]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+14776]
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3136]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+14752], 245
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+14752]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+14808]
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3168]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+14784], 245
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+14784]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+14840]
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3200]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+14816], 245
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+14816]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
mov eax, 10
kmovw k6, eax
vpermq ymm0 {{k6}} {{z}}, ymmword ptr [rdi+14080], 160
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14592]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14600]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14088]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14616]{{1to4}}
vpermq ymm1 {{k6}} {{z}}, ymmword ptr [rdi+14112], 160
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14624]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14632]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14120]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14648]{{1to4}}
vpermq ymm2 {{k6}} {{z}}, ymmword ptr [rdi+14144], 160
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14656]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14664]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14152]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14680]{{1to4}}
vpermq ymm3 {{k6}} {{z}}, ymmword ptr [rdi+14176], 160
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14688]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14696]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14184]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14712]{{1to4}}
vpermq ymm4 {{k6}} {{z}}, ymmword ptr [rdi+14208], 160
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14720]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14728]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14216]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14744]{{1to4}}
vpermq ymm5 {{k6}} {{z}}, ymmword ptr [rdi+14240], 160
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14752]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14760]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14248]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+14776]{{1to4}}
vpermq ymm6 {{k6}} {{z}}, ymmword ptr [rdi+14272], 160
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14784]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14792]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14280]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+14808]{{1to4}}
vpermq ymm7 {{k6}} {{z}}, ymmword ptr [rdi+14304], 160
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14816]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14824]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14312]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+14840]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+13056], ymm0
vmovdqu64 ymmword ptr [rdi+13088], ymm1
vmovdqu64 ymmword ptr [rdi+13120], ymm2
vmovdqu64 ymmword ptr [rdi+13152], ymm3
vmovdqu64 ymmword ptr [rdi+13184], ymm4
vmovdqu64 ymmword ptr [rdi+13216], ymm5
vmovdqu64 ymmword ptr [rdi+13248], ymm6
vmovdqu64 ymmword ptr [rdi+13280], ymm7
jmp 106f
105:
vpxorq ymm0, ymm0, ymm0
mov eax, 1
kmovw k1, eax
vpbroadcastq ymm16, qword ptr [rdi+7424]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k1}}, ymm0, ymm17
mov eax, 2
kmovw k2, eax
vpbroadcastq ymm18, qword ptr [rdi+7432]
vpsllq ymm19, ymm18, 2
vpaddq ymm0 {{k2}}, ymm0, ymm19
mov eax, 4
kmovw k3, eax
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+7440]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+7440]{{1to4}}
mov eax, 8
kmovw k4, eax
vpbroadcastq ymm20, qword ptr [rdi+7448]
vpsllq ymm21, ymm20, 2
vpaddq ymm0 {{k4}}, ymm0, ymm21
vpxorq ymm1, ymm1, ymm1
vpbroadcastq ymm22, qword ptr [rdi+7456]
vpsllq ymm23, ymm22, 2
vpaddq ymm1 {{k1}}, ymm1, ymm23
vpbroadcastq ymm24, qword ptr [rdi+7464]
vpsllq ymm25, ymm24, 2
vpaddq ymm1 {{k2}}, ymm1, ymm25
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+7472]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+7472]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+7480]
vpsllq ymm27, ymm26, 2
vpaddq ymm1 {{k4}}, ymm1, ymm27
vpxorq ymm2, ymm2, ymm2
vpbroadcastq ymm28, qword ptr [rdi+7488]
vpsllq ymm29, ymm28, 2
vpaddq ymm2 {{k1}}, ymm2, ymm29
vpbroadcastq ymm30, qword ptr [rdi+7496]
vpsllq ymm31, ymm30, 2
vpaddq ymm2 {{k2}}, ymm2, ymm31
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+7504]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+7504]{{1to4}}
vpbroadcastq ymm16, qword ptr [rdi+7512]
vpsllq ymm17, ymm16, 2
vpaddq ymm2 {{k4}}, ymm2, ymm17
vpxorq ymm3, ymm3, ymm3
vpbroadcastq ymm18, qword ptr [rdi+7520]
vpsllq ymm19, ymm18, 2
vpaddq ymm3 {{k1}}, ymm3, ymm19
vpbroadcastq ymm20, qword ptr [rdi+7528]
vpsllq ymm21, ymm20, 2
vpaddq ymm3 {{k2}}, ymm3, ymm21
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+7536]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+7536]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+7544]
vpsllq ymm23, ymm22, 2
vpaddq ymm3 {{k4}}, ymm3, ymm23
vpxorq ymm4, ymm4, ymm4
vpbroadcastq ymm24, qword ptr [rdi+7552]
vpsllq ymm25, ymm24, 2
vpaddq ymm4 {{k1}}, ymm4, ymm25
vpbroadcastq ymm26, qword ptr [rdi+7560]
vpsllq ymm27, ymm26, 2
vpaddq ymm4 {{k2}}, ymm4, ymm27
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+7568]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+7568]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+7576]
vpsllq ymm29, ymm28, 2
vpaddq ymm4 {{k4}}, ymm4, ymm29
vpxorq ymm5, ymm5, ymm5
vpbroadcastq ymm30, qword ptr [rdi+7584]
vpsllq ymm31, ymm30, 2
vpaddq ymm5 {{k1}}, ymm5, ymm31
vpbroadcastq ymm16, qword ptr [rdi+7592]
vpsllq ymm17, ymm16, 2
vpaddq ymm5 {{k2}}, ymm5, ymm17
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+7600]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+7600]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+7608]
vpsllq ymm19, ymm18, 2
vpaddq ymm5 {{k4}}, ymm5, ymm19
vpxorq ymm6, ymm6, ymm6
vpbroadcastq ymm20, qword ptr [rdi+7616]
vpsllq ymm21, ymm20, 2
vpaddq ymm6 {{k1}}, ymm6, ymm21
vpbroadcastq ymm22, qword ptr [rdi+7624]
vpsllq ymm23, ymm22, 2
vpaddq ymm6 {{k2}}, ymm6, ymm23
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+7632]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+7632]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+7640]
vpsllq ymm25, ymm24, 2
vpaddq ymm6 {{k4}}, ymm6, ymm25
vpxorq ymm7, ymm7, ymm7
vpbroadcastq ymm26, qword ptr [rdi+7648]
vpsllq ymm27, ymm26, 2
vpaddq ymm7 {{k1}}, ymm7, ymm27
vpbroadcastq ymm28, qword ptr [rdi+7656]
vpsllq ymm29, ymm28, 2
vpaddq ymm7 {{k2}}, ymm7, ymm29
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+7664]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+7664]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+7672]
vpsllq ymm31, ymm30, 2
vpaddq ymm7 {{k4}}, ymm7, ymm31
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+13056], ymm0
vmovdqu64 ymmword ptr [rdi+13088], ymm1
vmovdqu64 ymmword ptr [rdi+13120], ymm2
vmovdqu64 ymmword ptr [rdi+13152], ymm3
vmovdqu64 ymmword ptr [rdi+13184], ymm4
vmovdqu64 ymmword ptr [rdi+13216], ymm5
vmovdqu64 ymmword ptr [rdi+13248], ymm6
vmovdqu64 ymmword ptr [rdi+13280], ymm7
106:
mov eax, 7
kmovw k1, eax
vpermq ymm0 {{k1}} {{z}}, ymmword ptr [rdi+13056], 197
mov eax, 4
kmovw k2, eax
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13080]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4768]
vpermq ymm8 {{k1}} {{z}}, ymmword ptr [rdi+13056], 201
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+13080]{{1to4}}
vpermq ymm1 {{k1}} {{z}}, ymmword ptr [rdi+13088], 197
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13112]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4800]
vpermq ymm9 {{k1}} {{z}}, ymmword ptr [rdi+13088], 201
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+13112]{{1to4}}
vpermq ymm2 {{k1}} {{z}}, ymmword ptr [rdi+13120], 197
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13144]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4832]
vpermq ymm10 {{k1}} {{z}}, ymmword ptr [rdi+13120], 201
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+13144]{{1to4}}
vpermq ymm3 {{k1}} {{z}}, ymmword ptr [rdi+13152], 197
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13176]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4864]
vpermq ymm11 {{k1}} {{z}}, ymmword ptr [rdi+13152], 201
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+13176]{{1to4}}
vpermq ymm4 {{k1}} {{z}}, ymmword ptr [rdi+13184], 197
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13208]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4896]
vpermq ymm12 {{k1}} {{z}}, ymmword ptr [rdi+13184], 201
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+13208]{{1to4}}
vpermq ymm5 {{k1}} {{z}}, ymmword ptr [rdi+13216], 197
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13240]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4928]
vpermq ymm13 {{k1}} {{z}}, ymmword ptr [rdi+13216], 201
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+13240]{{1to4}}
vpermq ymm6 {{k1}} {{z}}, ymmword ptr [rdi+13248], 197
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13272]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4960]
vpermq ymm14 {{k1}} {{z}}, ymmword ptr [rdi+13248], 201
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+13272]{{1to4}}
vpermq ymm7 {{k1}} {{z}}, ymmword ptr [rdi+13280], 197
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13304]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4992]
vpermq ymm15 {{k1}} {{z}}, ymmword ptr [rdi+13280], 201
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+13304]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13312], ymm0
vmovdqu64 ymmword ptr [rdi+13344], ymm1
vmovdqu64 ymmword ptr [rdi+13376], ymm2
vmovdqu64 ymmword ptr [rdi+13408], ymm3
vmovdqu64 ymmword ptr [rdi+13440], ymm4
vmovdqu64 ymmword ptr [rdi+13472], ymm5
vmovdqu64 ymmword ptr [rdi+13504], ymm6
vmovdqu64 ymmword ptr [rdi+13536], ymm7
mov eax, 2
kmovw k3, eax
vpbroadcastq ymm0 {{k3}} {{z}}, qword ptr [rdi+13056]
mov eax, 1
kmovw k4, eax
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
mov eax, 8
kmovw k5, eax
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
mov eax, 6
kmovw k6, eax
vpbroadcastq ymm16, qword ptr [rdi+13312]
vpsllq ymm17, ymm16, 2
vpaddq ymm8 {{k6}}, ymm8, ymm17
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpbroadcastq ymm1 {{k3}} {{z}}, qword ptr [rdi+13088]
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+13344]
vpsllq ymm19, ymm18, 2
vpaddq ymm9 {{k6}}, ymm9, ymm19
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpbroadcastq ymm2 {{k3}} {{z}}, qword ptr [rdi+13120]
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+13376]
vpsllq ymm21, ymm20, 2
vpaddq ymm10 {{k6}}, ymm10, ymm21
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpbroadcastq ymm3 {{k3}} {{z}}, qword ptr [rdi+13152]
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+13408]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k6}}, ymm11, ymm23
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpbroadcastq ymm4 {{k3}} {{z}}, qword ptr [rdi+13184]
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+13440]
vpsllq ymm25, ymm24, 2
vpaddq ymm12 {{k6}}, ymm12, ymm25
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpbroadcastq ymm5 {{k3}} {{z}}, qword ptr [rdi+13216]
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+13472]
vpsllq ymm27, ymm26, 2
vpaddq ymm13 {{k6}}, ymm13, ymm27
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpbroadcastq ymm6 {{k3}} {{z}}, qword ptr [rdi+13248]
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+13504]
vpsllq ymm29, ymm28, 2
vpaddq ymm14 {{k6}}, ymm14, ymm29
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpbroadcastq ymm7 {{k3}} {{z}}, qword ptr [rdi+13280]
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+13536]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k6}}, ymm15, ymm31
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13568], ymm0
vmovdqu64 ymmword ptr [rdi+13600], ymm1
vmovdqu64 ymmword ptr [rdi+13632], ymm2
vmovdqu64 ymmword ptr [rdi+13664], ymm3
vmovdqu64 ymmword ptr [rdi+13696], ymm4
vmovdqu64 ymmword ptr [rdi+13728], ymm5
vmovdqu64 ymmword ptr [rdi+13760], ymm6
vmovdqu64 ymmword ptr [rdi+13792], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+13568]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+13600]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+13632]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+13664]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+13696]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+13728]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+13760]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+13792]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13824], ymm0
vmovdqu64 ymmword ptr [rdi+13856], ymm1
vmovdqu64 ymmword ptr [rdi+13888], ymm2
vmovdqu64 ymmword ptr [rdi+13920], ymm3
vmovdqu64 ymmword ptr [rdi+13952], ymm4
vmovdqu64 ymmword ptr [rdi+13984], ymm5
vmovdqu64 ymmword ptr [rdi+14016], ymm6
vmovdqu64 ymmword ptr [rdi+14048], ymm7
mov r11d, 3
108:
mov eax, 3
kmovw k1, eax
vpermq ymm0 {{k1}} {{z}}, ymmword ptr [rdi+13824], 224
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+13584]{{1to4}}
mov eax, 4
kmovw k2, eax
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13568]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13592]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5024]
vpbroadcastq ymm8 {{k2}} {{z}}, qword ptr [rdi+13568]
mov eax, 1
kmovw k3, eax
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13824]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+13584]{{1to4}}
mov eax, 2
kmovw k4, eax
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+13592]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+5280]
vpermq ymm1 {{k1}} {{z}}, ymmword ptr [rdi+13856], 224
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13600]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13624]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5056]
vpbroadcastq ymm9 {{k2}} {{z}}, qword ptr [rdi+13600]
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13856]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+13624]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+5312]
vpermq ymm2 {{k1}} {{z}}, ymmword ptr [rdi+13888], 224
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13632]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13656]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5088]
vpbroadcastq ymm10 {{k2}} {{z}}, qword ptr [rdi+13632]
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13888]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+13656]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+5344]
vpermq ymm3 {{k1}} {{z}}, ymmword ptr [rdi+13920], 224
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13664]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13688]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5120]
vpbroadcastq ymm11 {{k2}} {{z}}, qword ptr [rdi+13664]
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13920]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+13688]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+5376]
vpermq ymm4 {{k1}} {{z}}, ymmword ptr [rdi+13952], 224
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13696]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13720]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5152]
vpbroadcastq ymm12 {{k2}} {{z}}, qword ptr [rdi+13696]
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13952]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+13720]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+5408]
vpermq ymm5 {{k1}} {{z}}, ymmword ptr [rdi+13984], 224
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13728]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13752]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5184]
vpbroadcastq ymm13 {{k2}} {{z}}, qword ptr [rdi+13728]
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13984]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+13752]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+5440]
vpermq ymm6 {{k1}} {{z}}, ymmword ptr [rdi+14016], 224
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13760]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13784]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5216]
vpbroadcastq ymm14 {{k2}} {{z}}, qword ptr [rdi+13760]
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+14016]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+13784]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+5472]
vpermq ymm7 {{k1}} {{z}}, ymmword ptr [rdi+14048], 224
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13792]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13816]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+5248]
vpbroadcastq ymm15 {{k2}} {{z}}, qword ptr [rdi+13792]
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+14048]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+13816]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+5504]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13312], ymm0
vmovdqu64 ymmword ptr [rdi+13344], ymm1
vmovdqu64 ymmword ptr [rdi+13376], ymm2
vmovdqu64 ymmword ptr [rdi+13408], ymm3
vmovdqu64 ymmword ptr [rdi+13440], ymm4
vmovdqu64 ymmword ptr [rdi+13472], ymm5
vmovdqu64 ymmword ptr [rdi+13504], ymm6
vmovdqu64 ymmword ptr [rdi+13536], ymm7
vpbroadcastq ymm0 {{k4}} {{z}}, qword ptr [rdi+13568]
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
mov eax, 8
kmovw k5, eax
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5536]
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
mov eax, 6
kmovw k6, eax
vpbroadcastq ymm16, qword ptr [rdi+13312]
vpsllq ymm17, ymm16, 2
vpaddq ymm8 {{k6}}, ymm8, ymm17
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpbroadcastq ymm1 {{k4}} {{z}}, qword ptr [rdi+13600]
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5568]
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+13344]
vpsllq ymm19, ymm18, 2
vpaddq ymm9 {{k6}}, ymm9, ymm19
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpbroadcastq ymm2 {{k4}} {{z}}, qword ptr [rdi+13632]
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5600]
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+13376]
vpsllq ymm21, ymm20, 2
vpaddq ymm10 {{k6}}, ymm10, ymm21
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpbroadcastq ymm3 {{k4}} {{z}}, qword ptr [rdi+13664]
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5632]
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+13408]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k6}}, ymm11, ymm23
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpbroadcastq ymm4 {{k4}} {{z}}, qword ptr [rdi+13696]
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5664]
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+13440]
vpsllq ymm25, ymm24, 2
vpaddq ymm12 {{k6}}, ymm12, ymm25
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpbroadcastq ymm5 {{k4}} {{z}}, qword ptr [rdi+13728]
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5696]
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+13472]
vpsllq ymm27, ymm26, 2
vpaddq ymm13 {{k6}}, ymm13, ymm27
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpbroadcastq ymm6 {{k4}} {{z}}, qword ptr [rdi+13760]
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5728]
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+13504]
vpsllq ymm29, ymm28, 2
vpaddq ymm14 {{k6}}, ymm14, ymm29
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpbroadcastq ymm7 {{k4}} {{z}}, qword ptr [rdi+13792]
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+5760]
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+13536]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k6}}, ymm15, ymm31
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13568], ymm0
vmovdqu64 ymmword ptr [rdi+13600], ymm1
vmovdqu64 ymmword ptr [rdi+13632], ymm2
vmovdqu64 ymmword ptr [rdi+13664], ymm3
vmovdqu64 ymmword ptr [rdi+13696], ymm4
vmovdqu64 ymmword ptr [rdi+13728], ymm5
vmovdqu64 ymmword ptr [rdi+13760], ymm6
vmovdqu64 ymmword ptr [rdi+13792], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+13568]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+13600]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+13632]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+13664]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+13696]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+13728]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+13760]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+13792]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13824], ymm0
vmovdqu64 ymmword ptr [rdi+13856], ymm1
vmovdqu64 ymmword ptr [rdi+13888], ymm2
vmovdqu64 ymmword ptr [rdi+13920], ymm3
vmovdqu64 ymmword ptr [rdi+13952], ymm4
vmovdqu64 ymmword ptr [rdi+13984], ymm5
vmovdqu64 ymmword ptr [rdi+14016], ymm6
vmovdqu64 ymmword ptr [rdi+14048], ymm7
sub r11d, 1
jnz 108b
mov eax, 4
kmovw k1, eax
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+13824]
mov eax, 1
kmovw k2, eax
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13568]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
mov eax, 2
kmovw k3, eax
vpbroadcastq ymm16, qword ptr [rdi+7168]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k3}}, ymm0, ymm17
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+13584]{{1to4}}
mov eax, 8
kmovw k4, eax
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5792]
mov eax, 10
kmovw k5, eax
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+13568], 236
vpbroadcastq ymm18, qword ptr [rdi+7192]
vpsllq ymm19, ymm18, 2
vpaddq ymm8 {{k2}}, ymm8, ymm19
vpbroadcastq ymm20, qword ptr [rdi+12288]
vpsllq ymm21, ymm20, 2
vpaddq ymm8 {{k1}}, ymm8, ymm21
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+13856]
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13600]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+7200]
vpsllq ymm23, ymm22, 2
vpaddq ymm1 {{k3}}, ymm1, ymm23
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5824]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+13600], 236
vpbroadcastq ymm24, qword ptr [rdi+7224]
vpsllq ymm25, ymm24, 2
vpaddq ymm9 {{k2}}, ymm9, ymm25
vpbroadcastq ymm26, qword ptr [rdi+12320]
vpsllq ymm27, ymm26, 2
vpaddq ymm9 {{k1}}, ymm9, ymm27
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+13888]
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13632]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+7232]
vpsllq ymm29, ymm28, 2
vpaddq ymm2 {{k3}}, ymm2, ymm29
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5856]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+13632], 236
vpbroadcastq ymm30, qword ptr [rdi+7256]
vpsllq ymm31, ymm30, 2
vpaddq ymm10 {{k2}}, ymm10, ymm31
vpbroadcastq ymm16, qword ptr [rdi+12352]
vpsllq ymm17, ymm16, 2
vpaddq ymm10 {{k1}}, ymm10, ymm17
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+13920]
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13664]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+7264]
vpsllq ymm19, ymm18, 2
vpaddq ymm3 {{k3}}, ymm3, ymm19
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5888]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+13664], 236
vpbroadcastq ymm20, qword ptr [rdi+7288]
vpsllq ymm21, ymm20, 2
vpaddq ymm11 {{k2}}, ymm11, ymm21
vpbroadcastq ymm22, qword ptr [rdi+12384]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k1}}, ymm11, ymm23
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+13952]
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13696]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+7296]
vpsllq ymm25, ymm24, 2
vpaddq ymm4 {{k3}}, ymm4, ymm25
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5920]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+13696], 236
vpbroadcastq ymm26, qword ptr [rdi+7320]
vpsllq ymm27, ymm26, 2
vpaddq ymm12 {{k2}}, ymm12, ymm27
vpbroadcastq ymm28, qword ptr [rdi+12416]
vpsllq ymm29, ymm28, 2
vpaddq ymm12 {{k1}}, ymm12, ymm29
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+13984]
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13728]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+7328]
vpsllq ymm31, ymm30, 2
vpaddq ymm5 {{k3}}, ymm5, ymm31
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5952]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+13728], 236
vpbroadcastq ymm16, qword ptr [rdi+7352]
vpsllq ymm17, ymm16, 2
vpaddq ymm13 {{k2}}, ymm13, ymm17
vpbroadcastq ymm18, qword ptr [rdi+12448]
vpsllq ymm19, ymm18, 2
vpaddq ymm13 {{k1}}, ymm13, ymm19
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+14016]
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13760]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+7360]
vpsllq ymm21, ymm20, 2
vpaddq ymm6 {{k3}}, ymm6, ymm21
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5984]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+13760], 236
vpbroadcastq ymm22, qword ptr [rdi+7384]
vpsllq ymm23, ymm22, 2
vpaddq ymm14 {{k2}}, ymm14, ymm23
vpbroadcastq ymm24, qword ptr [rdi+12480]
vpsllq ymm25, ymm24, 2
vpaddq ymm14 {{k1}}, ymm14, ymm25
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+14048]
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13792]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+7392]
vpsllq ymm27, ymm26, 2
vpaddq ymm7 {{k3}}, ymm7, ymm27
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+6016]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+13792], 236
vpbroadcastq ymm28, qword ptr [rdi+7416]
vpsllq ymm29, ymm28, 2
vpaddq ymm15 {{k2}}, ymm15, ymm29
vpbroadcastq ymm30, qword ptr [rdi+12512]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k1}}, ymm15, ymm31
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
vmovdqu64 ymm0 {{k3}} {{z}}, ymmword ptr [rdi+14080]
vpbroadcastq ymm16, qword ptr [rdi+7176]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k2}}, ymm0, ymm17
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+6048]
mov eax, 3
kmovw k6, eax
vpermq ymm8 {{k6}} {{z}}, ymmword ptr [rdi+14080], 231
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+7184]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+7184]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+6048]
vmovdqu64 ymm1 {{k3}} {{z}}, ymmword ptr [rdi+14112]
vpbroadcastq ymm18, qword ptr [rdi+7208]
vpsllq ymm19, ymm18, 2
vpaddq ymm1 {{k2}}, ymm1, ymm19
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+6080]
vpermq ymm9 {{k6}} {{z}}, ymmword ptr [rdi+14112], 231
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+7216]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+7216]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+6080]
vmovdqu64 ymm2 {{k3}} {{z}}, ymmword ptr [rdi+14144]
vpbroadcastq ymm20, qword ptr [rdi+7240]
vpsllq ymm21, ymm20, 2
vpaddq ymm2 {{k2}}, ymm2, ymm21
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+6112]
vpermq ymm10 {{k6}} {{z}}, ymmword ptr [rdi+14144], 231
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+7248]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+7248]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+6112]
vmovdqu64 ymm3 {{k3}} {{z}}, ymmword ptr [rdi+14176]
vpbroadcastq ymm22, qword ptr [rdi+7272]
vpsllq ymm23, ymm22, 2
vpaddq ymm3 {{k2}}, ymm3, ymm23
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+6144]
vpermq ymm11 {{k6}} {{z}}, ymmword ptr [rdi+14176], 231
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+7280]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+7280]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+6144]
vmovdqu64 ymm4 {{k3}} {{z}}, ymmword ptr [rdi+14208]
vpbroadcastq ymm24, qword ptr [rdi+7304]
vpsllq ymm25, ymm24, 2
vpaddq ymm4 {{k2}}, ymm4, ymm25
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+6176]
vpermq ymm12 {{k6}} {{z}}, ymmword ptr [rdi+14208], 231
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+7312]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+7312]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+6176]
vmovdqu64 ymm5 {{k3}} {{z}}, ymmword ptr [rdi+14240]
vpbroadcastq ymm26, qword ptr [rdi+7336]
vpsllq ymm27, ymm26, 2
vpaddq ymm5 {{k2}}, ymm5, ymm27
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+6208]
vpermq ymm13 {{k6}} {{z}}, ymmword ptr [rdi+14240], 231
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+7344]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+7344]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+6208]
vmovdqu64 ymm6 {{k3}} {{z}}, ymmword ptr [rdi+14272]
vpbroadcastq ymm28, qword ptr [rdi+7368]
vpsllq ymm29, ymm28, 2
vpaddq ymm6 {{k2}}, ymm6, ymm29
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+6240]
vpermq ymm14 {{k6}} {{z}}, ymmword ptr [rdi+14272], 231
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+7376]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+7376]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+6240]
vmovdqu64 ymm7 {{k3}} {{z}}, ymmword ptr [rdi+14304]
vpbroadcastq ymm30, qword ptr [rdi+7400]
vpsllq ymm31, ymm30, 2
vpaddq ymm7 {{k2}}, ymm7, ymm31
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+6272]
vpermq ymm15 {{k6}} {{z}}, ymmword ptr [rdi+14304], 231
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+7408]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+7408]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+6272]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14336], ymm0
vmovdqu64 ymmword ptr [rdi+14368], ymm1
vmovdqu64 ymmword ptr [rdi+14400], ymm2
vmovdqu64 ymmword ptr [rdi+14432], ymm3
vmovdqu64 ymmword ptr [rdi+14464], ymm4
vmovdqu64 ymmword ptr [rdi+14496], ymm5
vmovdqu64 ymmword ptr [rdi+14528], ymm6
vmovdqu64 ymmword ptr [rdi+14560], ymm7
mov eax, 6
kmovw k7, eax
vpermq ymm0 {{k7}} {{z}}, ymmword ptr [rdi+14080], 196
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14096]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+3232]
mov eax, 7
kmovw k5, eax
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+14336], 212
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+14088]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+6304]
vpermq ymm1 {{k7}} {{z}}, ymmword ptr [rdi+14112], 196
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14128]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3264]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+14368], 212
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+14120]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+6336]
vpermq ymm2 {{k7}} {{z}}, ymmword ptr [rdi+14144], 196
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14160]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3296]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+14400], 212
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+14152]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+6368]
vpermq ymm3 {{k7}} {{z}}, ymmword ptr [rdi+14176], 196
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14192]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3328]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+14432], 212
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+14184]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+6400]
vpermq ymm4 {{k7}} {{z}}, ymmword ptr [rdi+14208], 196
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14224]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3360]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+14464], 212
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+14216]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+6432]
vpermq ymm5 {{k7}} {{z}}, ymmword ptr [rdi+14240], 196
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14256]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3392]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+14496], 212
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+14248]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+6464]
vpermq ymm6 {{k7}} {{z}}, ymmword ptr [rdi+14272], 196
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14288]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3424]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+14528], 212
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+14280]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+6496]
vpermq ymm7 {{k7}} {{z}}, ymmword ptr [rdi+14304], 196
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14320]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3456]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+14560], 212
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+14312]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+6528]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14592], ymm0
vmovdqu64 ymmword ptr [rdi+14624], ymm1
vmovdqu64 ymmword ptr [rdi+14656], ymm2
vmovdqu64 ymmword ptr [rdi+14688], ymm3
vmovdqu64 ymmword ptr [rdi+14720], ymm4
vmovdqu64 ymmword ptr [rdi+14752], ymm5
vmovdqu64 ymmword ptr [rdi+14784], ymm6
vmovdqu64 ymmword ptr [rdi+14816], ymm7
vpbroadcastq ymm0 {{k3}} {{z}}, qword ptr [rdi+14096]
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14616]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+2976]
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+14592], 245
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+14592]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpbroadcastq ymm1 {{k3}} {{z}}, qword ptr [rdi+14128]
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14648]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3008]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+14624], 245
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+14624]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpbroadcastq ymm2 {{k3}} {{z}}, qword ptr [rdi+14160]
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14680]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3040]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+14656], 245
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+14656]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpbroadcastq ymm3 {{k3}} {{z}}, qword ptr [rdi+14192]
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14712]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3072]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+14688], 245
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+14688]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpbroadcastq ymm4 {{k3}} {{z}}, qword ptr [rdi+14224]
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14744]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3104]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+14720], 245
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+14720]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpbroadcastq ymm5 {{k3}} {{z}}, qword ptr [rdi+14256]
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+14776]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3136]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+14752], 245
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+14752]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpbroadcastq ymm6 {{k3}} {{z}}, qword ptr [rdi+14288]
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+14808]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3168]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+14784], 245
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+14784]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpbroadcastq ymm7 {{k3}} {{z}}, qword ptr [rdi+14320]
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+14840]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3200]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+14816], 245
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+14816]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
mov eax, 10
kmovw k6, eax
vpermq ymm0 {{k6}} {{z}}, ymmword ptr [rdi+14080], 160
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14592]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14600]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14088]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14616]{{1to4}}
vpermq ymm1 {{k6}} {{z}}, ymmword ptr [rdi+14112], 160
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14624]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14632]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14120]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14648]{{1to4}}
vpermq ymm2 {{k6}} {{z}}, ymmword ptr [rdi+14144], 160
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14656]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14664]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14152]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14680]{{1to4}}
vpermq ymm3 {{k6}} {{z}}, ymmword ptr [rdi+14176], 160
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14688]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14696]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14184]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14712]{{1to4}}
vpermq ymm4 {{k6}} {{z}}, ymmword ptr [rdi+14208], 160
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14720]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14728]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14216]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14744]{{1to4}}
vpermq ymm5 {{k6}} {{z}}, ymmword ptr [rdi+14240], 160
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14752]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14760]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14248]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+14776]{{1to4}}
vpermq ymm6 {{k6}} {{z}}, ymmword ptr [rdi+14272], 160
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14784]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14792]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14280]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+14808]{{1to4}}
vpermq ymm7 {{k6}} {{z}}, ymmword ptr [rdi+14304], 160
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14816]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14824]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14312]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+14840]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+13056], ymm0
vmovdqu64 ymmword ptr [rdi+13088], ymm1
vmovdqu64 ymmword ptr [rdi+13120], ymm2
vmovdqu64 ymmword ptr [rdi+13152], ymm3
vmovdqu64 ymmword ptr [rdi+13184], ymm4
vmovdqu64 ymmword ptr [rdi+13216], ymm5
vmovdqu64 ymmword ptr [rdi+13248], ymm6
vmovdqu64 ymmword ptr [rdi+13280], ymm7
mov eax, 7
kmovw k1, eax
vpermq ymm0 {{k1}} {{z}}, ymmword ptr [rdi+13056], 197
mov eax, 4
kmovw k2, eax
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13080]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4768]
vpermq ymm8 {{k1}} {{z}}, ymmword ptr [rdi+13056], 201
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+13080]{{1to4}}
vpermq ymm1 {{k1}} {{z}}, ymmword ptr [rdi+13088], 197
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13112]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4800]
vpermq ymm9 {{k1}} {{z}}, ymmword ptr [rdi+13088], 201
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+13112]{{1to4}}
vpermq ymm2 {{k1}} {{z}}, ymmword ptr [rdi+13120], 197
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13144]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4832]
vpermq ymm10 {{k1}} {{z}}, ymmword ptr [rdi+13120], 201
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+13144]{{1to4}}
vpermq ymm3 {{k1}} {{z}}, ymmword ptr [rdi+13152], 197
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13176]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4864]
vpermq ymm11 {{k1}} {{z}}, ymmword ptr [rdi+13152], 201
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+13176]{{1to4}}
vpermq ymm4 {{k1}} {{z}}, ymmword ptr [rdi+13184], 197
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13208]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4896]
vpermq ymm12 {{k1}} {{z}}, ymmword ptr [rdi+13184], 201
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+13208]{{1to4}}
vpermq ymm5 {{k1}} {{z}}, ymmword ptr [rdi+13216], 197
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13240]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4928]
vpermq ymm13 {{k1}} {{z}}, ymmword ptr [rdi+13216], 201
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+13240]{{1to4}}
vpermq ymm6 {{k1}} {{z}}, ymmword ptr [rdi+13248], 197
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13272]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4960]
vpermq ymm14 {{k1}} {{z}}, ymmword ptr [rdi+13248], 201
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+13272]{{1to4}}
vpermq ymm7 {{k1}} {{z}}, ymmword ptr [rdi+13280], 197
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13304]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4992]
vpermq ymm15 {{k1}} {{z}}, ymmword ptr [rdi+13280], 201
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+13304]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13312], ymm0
vmovdqu64 ymmword ptr [rdi+13344], ymm1
vmovdqu64 ymmword ptr [rdi+13376], ymm2
vmovdqu64 ymmword ptr [rdi+13408], ymm3
vmovdqu64 ymmword ptr [rdi+13440], ymm4
vmovdqu64 ymmword ptr [rdi+13472], ymm5
vmovdqu64 ymmword ptr [rdi+13504], ymm6
vmovdqu64 ymmword ptr [rdi+13536], ymm7
mov eax, 2
kmovw k3, eax
vpbroadcastq ymm0 {{k3}} {{z}}, qword ptr [rdi+13056]
mov eax, 1
kmovw k4, eax
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
mov eax, 8
kmovw k5, eax
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
mov eax, 6
kmovw k6, eax
vpbroadcastq ymm16, qword ptr [rdi+13312]
vpsllq ymm17, ymm16, 2
vpaddq ymm8 {{k6}}, ymm8, ymm17
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpbroadcastq ymm1 {{k3}} {{z}}, qword ptr [rdi+13088]
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+13344]
vpsllq ymm19, ymm18, 2
vpaddq ymm9 {{k6}}, ymm9, ymm19
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpbroadcastq ymm2 {{k3}} {{z}}, qword ptr [rdi+13120]
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+13376]
vpsllq ymm21, ymm20, 2
vpaddq ymm10 {{k6}}, ymm10, ymm21
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpbroadcastq ymm3 {{k3}} {{z}}, qword ptr [rdi+13152]
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+13408]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k6}}, ymm11, ymm23
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpbroadcastq ymm4 {{k3}} {{z}}, qword ptr [rdi+13184]
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+13440]
vpsllq ymm25, ymm24, 2
vpaddq ymm12 {{k6}}, ymm12, ymm25
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpbroadcastq ymm5 {{k3}} {{z}}, qword ptr [rdi+13216]
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+13472]
vpsllq ymm27, ymm26, 2
vpaddq ymm13 {{k6}}, ymm13, ymm27
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpbroadcastq ymm6 {{k3}} {{z}}, qword ptr [rdi+13248]
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+13504]
vpsllq ymm29, ymm28, 2
vpaddq ymm14 {{k6}}, ymm14, ymm29
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpbroadcastq ymm7 {{k3}} {{z}}, qword ptr [rdi+13280]
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+13536]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k6}}, ymm15, ymm31
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13568], ymm0
vmovdqu64 ymmword ptr [rdi+13600], ymm1
vmovdqu64 ymmword ptr [rdi+13632], ymm2
vmovdqu64 ymmword ptr [rdi+13664], ymm3
vmovdqu64 ymmword ptr [rdi+13696], ymm4
vmovdqu64 ymmword ptr [rdi+13728], ymm5
vmovdqu64 ymmword ptr [rdi+13760], ymm6
vmovdqu64 ymmword ptr [rdi+13792], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+13568]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+13600]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+13632]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+13664]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+13696]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+13728]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+13760]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+13792]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13824], ymm0
vmovdqu64 ymmword ptr [rdi+13856], ymm1
vmovdqu64 ymmword ptr [rdi+13888], ymm2
vmovdqu64 ymmword ptr [rdi+13920], ymm3
vmovdqu64 ymmword ptr [rdi+13952], ymm4
vmovdqu64 ymmword ptr [rdi+13984], ymm5
vmovdqu64 ymmword ptr [rdi+14016], ymm6
vmovdqu64 ymmword ptr [rdi+14048], ymm7
mov r11d, 3
109:
mov eax, 3
kmovw k1, eax
vpermq ymm0 {{k1}} {{z}}, ymmword ptr [rdi+13824], 224
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+13584]{{1to4}}
mov eax, 4
kmovw k2, eax
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13568]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13592]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5024]
vpbroadcastq ymm8 {{k2}} {{z}}, qword ptr [rdi+13568]
mov eax, 1
kmovw k3, eax
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13824]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+13584]{{1to4}}
mov eax, 2
kmovw k4, eax
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+13592]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+5280]
vpermq ymm1 {{k1}} {{z}}, ymmword ptr [rdi+13856], 224
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13600]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13624]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5056]
vpbroadcastq ymm9 {{k2}} {{z}}, qword ptr [rdi+13600]
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13856]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+13624]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+5312]
vpermq ymm2 {{k1}} {{z}}, ymmword ptr [rdi+13888], 224
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13632]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13656]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5088]
vpbroadcastq ymm10 {{k2}} {{z}}, qword ptr [rdi+13632]
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13888]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+13656]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+5344]
vpermq ymm3 {{k1}} {{z}}, ymmword ptr [rdi+13920], 224
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13664]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13688]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5120]
vpbroadcastq ymm11 {{k2}} {{z}}, qword ptr [rdi+13664]
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13920]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+13688]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+5376]
vpermq ymm4 {{k1}} {{z}}, ymmword ptr [rdi+13952], 224
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13696]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13720]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5152]
vpbroadcastq ymm12 {{k2}} {{z}}, qword ptr [rdi+13696]
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13952]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+13720]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+5408]
vpermq ymm5 {{k1}} {{z}}, ymmword ptr [rdi+13984], 224
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13728]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13752]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5184]
vpbroadcastq ymm13 {{k2}} {{z}}, qword ptr [rdi+13728]
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13984]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+13752]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+5440]
vpermq ymm6 {{k1}} {{z}}, ymmword ptr [rdi+14016], 224
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13760]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13784]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5216]
vpbroadcastq ymm14 {{k2}} {{z}}, qword ptr [rdi+13760]
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+14016]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+13784]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+5472]
vpermq ymm7 {{k1}} {{z}}, ymmword ptr [rdi+14048], 224
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13792]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13816]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+5248]
vpbroadcastq ymm15 {{k2}} {{z}}, qword ptr [rdi+13792]
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+14048]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+13816]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+5504]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13312], ymm0
vmovdqu64 ymmword ptr [rdi+13344], ymm1
vmovdqu64 ymmword ptr [rdi+13376], ymm2
vmovdqu64 ymmword ptr [rdi+13408], ymm3
vmovdqu64 ymmword ptr [rdi+13440], ymm4
vmovdqu64 ymmword ptr [rdi+13472], ymm5
vmovdqu64 ymmword ptr [rdi+13504], ymm6
vmovdqu64 ymmword ptr [rdi+13536], ymm7
vpbroadcastq ymm0 {{k4}} {{z}}, qword ptr [rdi+13568]
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
mov eax, 8
kmovw k5, eax
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5536]
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
mov eax, 6
kmovw k6, eax
vpbroadcastq ymm16, qword ptr [rdi+13312]
vpsllq ymm17, ymm16, 2
vpaddq ymm8 {{k6}}, ymm8, ymm17
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpbroadcastq ymm1 {{k4}} {{z}}, qword ptr [rdi+13600]
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5568]
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+13344]
vpsllq ymm19, ymm18, 2
vpaddq ymm9 {{k6}}, ymm9, ymm19
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpbroadcastq ymm2 {{k4}} {{z}}, qword ptr [rdi+13632]
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5600]
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+13376]
vpsllq ymm21, ymm20, 2
vpaddq ymm10 {{k6}}, ymm10, ymm21
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpbroadcastq ymm3 {{k4}} {{z}}, qword ptr [rdi+13664]
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5632]
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+13408]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k6}}, ymm11, ymm23
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpbroadcastq ymm4 {{k4}} {{z}}, qword ptr [rdi+13696]
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5664]
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+13440]
vpsllq ymm25, ymm24, 2
vpaddq ymm12 {{k6}}, ymm12, ymm25
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpbroadcastq ymm5 {{k4}} {{z}}, qword ptr [rdi+13728]
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5696]
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+13472]
vpsllq ymm27, ymm26, 2
vpaddq ymm13 {{k6}}, ymm13, ymm27
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpbroadcastq ymm6 {{k4}} {{z}}, qword ptr [rdi+13760]
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5728]
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+13504]
vpsllq ymm29, ymm28, 2
vpaddq ymm14 {{k6}}, ymm14, ymm29
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpbroadcastq ymm7 {{k4}} {{z}}, qword ptr [rdi+13792]
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+5760]
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+13536]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k6}}, ymm15, ymm31
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13568], ymm0
vmovdqu64 ymmword ptr [rdi+13600], ymm1
vmovdqu64 ymmword ptr [rdi+13632], ymm2
vmovdqu64 ymmword ptr [rdi+13664], ymm3
vmovdqu64 ymmword ptr [rdi+13696], ymm4
vmovdqu64 ymmword ptr [rdi+13728], ymm5
vmovdqu64 ymmword ptr [rdi+13760], ymm6
vmovdqu64 ymmword ptr [rdi+13792], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+13568]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+13600]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+13632]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+13664]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+13696]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+13728]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+13760]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+13792]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13824], ymm0
vmovdqu64 ymmword ptr [rdi+13856], ymm1
vmovdqu64 ymmword ptr [rdi+13888], ymm2
vmovdqu64 ymmword ptr [rdi+13920], ymm3
vmovdqu64 ymmword ptr [rdi+13952], ymm4
vmovdqu64 ymmword ptr [rdi+13984], ymm5
vmovdqu64 ymmword ptr [rdi+14016], ymm6
vmovdqu64 ymmword ptr [rdi+14048], ymm7
sub r11d, 1
jnz 109b
mov eax, 4
kmovw k1, eax
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+13824]
mov eax, 1
kmovw k2, eax
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13568]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
mov eax, 2
kmovw k3, eax
vpbroadcastq ymm16, qword ptr [rdi+6912]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k3}}, ymm0, ymm17
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+13584]{{1to4}}
mov eax, 8
kmovw k4, eax
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5792]
mov eax, 10
kmovw k5, eax
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+13568], 236
vpbroadcastq ymm18, qword ptr [rdi+6936]
vpsllq ymm19, ymm18, 2
vpaddq ymm8 {{k2}}, ymm8, ymm19
vpbroadcastq ymm20, qword ptr [rdi+12032]
vpsllq ymm21, ymm20, 2
vpaddq ymm8 {{k1}}, ymm8, ymm21
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+13856]
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13600]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+6944]
vpsllq ymm23, ymm22, 2
vpaddq ymm1 {{k3}}, ymm1, ymm23
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5824]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+13600], 236
vpbroadcastq ymm24, qword ptr [rdi+6968]
vpsllq ymm25, ymm24, 2
vpaddq ymm9 {{k2}}, ymm9, ymm25
vpbroadcastq ymm26, qword ptr [rdi+12064]
vpsllq ymm27, ymm26, 2
vpaddq ymm9 {{k1}}, ymm9, ymm27
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+13888]
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13632]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+6976]
vpsllq ymm29, ymm28, 2
vpaddq ymm2 {{k3}}, ymm2, ymm29
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5856]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+13632], 236
vpbroadcastq ymm30, qword ptr [rdi+7000]
vpsllq ymm31, ymm30, 2
vpaddq ymm10 {{k2}}, ymm10, ymm31
vpbroadcastq ymm16, qword ptr [rdi+12096]
vpsllq ymm17, ymm16, 2
vpaddq ymm10 {{k1}}, ymm10, ymm17
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+13920]
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13664]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+7008]
vpsllq ymm19, ymm18, 2
vpaddq ymm3 {{k3}}, ymm3, ymm19
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5888]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+13664], 236
vpbroadcastq ymm20, qword ptr [rdi+7032]
vpsllq ymm21, ymm20, 2
vpaddq ymm11 {{k2}}, ymm11, ymm21
vpbroadcastq ymm22, qword ptr [rdi+12128]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k1}}, ymm11, ymm23
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+13952]
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13696]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+7040]
vpsllq ymm25, ymm24, 2
vpaddq ymm4 {{k3}}, ymm4, ymm25
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5920]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+13696], 236
vpbroadcastq ymm26, qword ptr [rdi+7064]
vpsllq ymm27, ymm26, 2
vpaddq ymm12 {{k2}}, ymm12, ymm27
vpbroadcastq ymm28, qword ptr [rdi+12160]
vpsllq ymm29, ymm28, 2
vpaddq ymm12 {{k1}}, ymm12, ymm29
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+13984]
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13728]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+7072]
vpsllq ymm31, ymm30, 2
vpaddq ymm5 {{k3}}, ymm5, ymm31
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5952]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+13728], 236
vpbroadcastq ymm16, qword ptr [rdi+7096]
vpsllq ymm17, ymm16, 2
vpaddq ymm13 {{k2}}, ymm13, ymm17
vpbroadcastq ymm18, qword ptr [rdi+12192]
vpsllq ymm19, ymm18, 2
vpaddq ymm13 {{k1}}, ymm13, ymm19
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+14016]
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13760]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+7104]
vpsllq ymm21, ymm20, 2
vpaddq ymm6 {{k3}}, ymm6, ymm21
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5984]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+13760], 236
vpbroadcastq ymm22, qword ptr [rdi+7128]
vpsllq ymm23, ymm22, 2
vpaddq ymm14 {{k2}}, ymm14, ymm23
vpbroadcastq ymm24, qword ptr [rdi+12224]
vpsllq ymm25, ymm24, 2
vpaddq ymm14 {{k1}}, ymm14, ymm25
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+14048]
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13792]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+7136]
vpsllq ymm27, ymm26, 2
vpaddq ymm7 {{k3}}, ymm7, ymm27
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+6016]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+13792], 236
vpbroadcastq ymm28, qword ptr [rdi+7160]
vpsllq ymm29, ymm28, 2
vpaddq ymm15 {{k2}}, ymm15, ymm29
vpbroadcastq ymm30, qword ptr [rdi+12256]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k1}}, ymm15, ymm31
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
vmovdqu64 ymm0 {{k3}} {{z}}, ymmword ptr [rdi+14080]
vpbroadcastq ymm16, qword ptr [rdi+6920]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k2}}, ymm0, ymm17
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+6048]
mov eax, 3
kmovw k6, eax
vpermq ymm8 {{k6}} {{z}}, ymmword ptr [rdi+14080], 231
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+6928]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+6928]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+6048]
vmovdqu64 ymm1 {{k3}} {{z}}, ymmword ptr [rdi+14112]
vpbroadcastq ymm18, qword ptr [rdi+6952]
vpsllq ymm19, ymm18, 2
vpaddq ymm1 {{k2}}, ymm1, ymm19
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+6080]
vpermq ymm9 {{k6}} {{z}}, ymmword ptr [rdi+14112], 231
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+6960]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+6960]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+6080]
vmovdqu64 ymm2 {{k3}} {{z}}, ymmword ptr [rdi+14144]
vpbroadcastq ymm20, qword ptr [rdi+6984]
vpsllq ymm21, ymm20, 2
vpaddq ymm2 {{k2}}, ymm2, ymm21
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+6112]
vpermq ymm10 {{k6}} {{z}}, ymmword ptr [rdi+14144], 231
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+6992]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+6992]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+6112]
vmovdqu64 ymm3 {{k3}} {{z}}, ymmword ptr [rdi+14176]
vpbroadcastq ymm22, qword ptr [rdi+7016]
vpsllq ymm23, ymm22, 2
vpaddq ymm3 {{k2}}, ymm3, ymm23
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+6144]
vpermq ymm11 {{k6}} {{z}}, ymmword ptr [rdi+14176], 231
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+7024]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+7024]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+6144]
vmovdqu64 ymm4 {{k3}} {{z}}, ymmword ptr [rdi+14208]
vpbroadcastq ymm24, qword ptr [rdi+7048]
vpsllq ymm25, ymm24, 2
vpaddq ymm4 {{k2}}, ymm4, ymm25
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+6176]
vpermq ymm12 {{k6}} {{z}}, ymmword ptr [rdi+14208], 231
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+7056]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+7056]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+6176]
vmovdqu64 ymm5 {{k3}} {{z}}, ymmword ptr [rdi+14240]
vpbroadcastq ymm26, qword ptr [rdi+7080]
vpsllq ymm27, ymm26, 2
vpaddq ymm5 {{k2}}, ymm5, ymm27
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+6208]
vpermq ymm13 {{k6}} {{z}}, ymmword ptr [rdi+14240], 231
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+7088]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+7088]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+6208]
vmovdqu64 ymm6 {{k3}} {{z}}, ymmword ptr [rdi+14272]
vpbroadcastq ymm28, qword ptr [rdi+7112]
vpsllq ymm29, ymm28, 2
vpaddq ymm6 {{k2}}, ymm6, ymm29
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+6240]
vpermq ymm14 {{k6}} {{z}}, ymmword ptr [rdi+14272], 231
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+7120]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+7120]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+6240]
vmovdqu64 ymm7 {{k3}} {{z}}, ymmword ptr [rdi+14304]
vpbroadcastq ymm30, qword ptr [rdi+7144]
vpsllq ymm31, ymm30, 2
vpaddq ymm7 {{k2}}, ymm7, ymm31
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+6272]
vpermq ymm15 {{k6}} {{z}}, ymmword ptr [rdi+14304], 231
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+7152]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+7152]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+6272]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14336], ymm0
vmovdqu64 ymmword ptr [rdi+14368], ymm1
vmovdqu64 ymmword ptr [rdi+14400], ymm2
vmovdqu64 ymmword ptr [rdi+14432], ymm3
vmovdqu64 ymmword ptr [rdi+14464], ymm4
vmovdqu64 ymmword ptr [rdi+14496], ymm5
vmovdqu64 ymmword ptr [rdi+14528], ymm6
vmovdqu64 ymmword ptr [rdi+14560], ymm7
mov eax, 6
kmovw k7, eax
vpermq ymm0 {{k7}} {{z}}, ymmword ptr [rdi+14080], 196
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14096]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+3232]
mov eax, 7
kmovw k5, eax
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+14336], 212
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+14088]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+6304]
vpermq ymm1 {{k7}} {{z}}, ymmword ptr [rdi+14112], 196
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14128]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3264]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+14368], 212
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+14120]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+6336]
vpermq ymm2 {{k7}} {{z}}, ymmword ptr [rdi+14144], 196
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14160]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3296]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+14400], 212
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+14152]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+6368]
vpermq ymm3 {{k7}} {{z}}, ymmword ptr [rdi+14176], 196
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14192]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3328]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+14432], 212
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+14184]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+6400]
vpermq ymm4 {{k7}} {{z}}, ymmword ptr [rdi+14208], 196
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14224]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3360]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+14464], 212
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+14216]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+6432]
vpermq ymm5 {{k7}} {{z}}, ymmword ptr [rdi+14240], 196
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14256]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3392]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+14496], 212
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+14248]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+6464]
vpermq ymm6 {{k7}} {{z}}, ymmword ptr [rdi+14272], 196
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14288]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3424]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+14528], 212
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+14280]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+6496]
vpermq ymm7 {{k7}} {{z}}, ymmword ptr [rdi+14304], 196
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14320]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3456]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+14560], 212
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+14312]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+6528]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14592], ymm0
vmovdqu64 ymmword ptr [rdi+14624], ymm1
vmovdqu64 ymmword ptr [rdi+14656], ymm2
vmovdqu64 ymmword ptr [rdi+14688], ymm3
vmovdqu64 ymmword ptr [rdi+14720], ymm4
vmovdqu64 ymmword ptr [rdi+14752], ymm5
vmovdqu64 ymmword ptr [rdi+14784], ymm6
vmovdqu64 ymmword ptr [rdi+14816], ymm7
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+14616]
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+2976]
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+14592], 245
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+14592]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+14648]
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3008]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+14624], 245
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+14624]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+14680]
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3040]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+14656], 245
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+14656]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+14712]
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3072]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+14688], 245
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+14688]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+14744]
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3104]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+14720], 245
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+14720]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+14776]
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3136]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+14752], 245
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+14752]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+14808]
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3168]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+14784], 245
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+14784]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+14840]
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3200]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+14816], 245
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+14816]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
mov eax, 10
kmovw k6, eax
vpermq ymm0 {{k6}} {{z}}, ymmword ptr [rdi+14080], 160
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14592]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14600]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14088]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14616]{{1to4}}
vpermq ymm1 {{k6}} {{z}}, ymmword ptr [rdi+14112], 160
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14624]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14632]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14120]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14648]{{1to4}}
vpermq ymm2 {{k6}} {{z}}, ymmword ptr [rdi+14144], 160
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14656]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14664]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14152]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14680]{{1to4}}
vpermq ymm3 {{k6}} {{z}}, ymmword ptr [rdi+14176], 160
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14688]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14696]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14184]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14712]{{1to4}}
vpermq ymm4 {{k6}} {{z}}, ymmword ptr [rdi+14208], 160
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14720]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14728]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14216]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14744]{{1to4}}
vpermq ymm5 {{k6}} {{z}}, ymmword ptr [rdi+14240], 160
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14752]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14760]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14248]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+14776]{{1to4}}
vpermq ymm6 {{k6}} {{z}}, ymmword ptr [rdi+14272], 160
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14784]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14792]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14280]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+14808]{{1to4}}
vpermq ymm7 {{k6}} {{z}}, ymmword ptr [rdi+14304], 160
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14816]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14824]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14312]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+14840]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+13056], ymm0
vmovdqu64 ymmword ptr [rdi+13088], ymm1
vmovdqu64 ymmword ptr [rdi+13120], ymm2
vmovdqu64 ymmword ptr [rdi+13152], ymm3
vmovdqu64 ymmword ptr [rdi+13184], ymm4
vmovdqu64 ymmword ptr [rdi+13216], ymm5
vmovdqu64 ymmword ptr [rdi+13248], ymm6
vmovdqu64 ymmword ptr [rdi+13280], ymm7
mov eax, 7
kmovw k1, eax
vpermq ymm0 {{k1}} {{z}}, ymmword ptr [rdi+13056], 197
mov eax, 4
kmovw k2, eax
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13080]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+4768]
vpermq ymm8 {{k1}} {{z}}, ymmword ptr [rdi+13056], 201
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+13080]{{1to4}}
vpermq ymm1 {{k1}} {{z}}, ymmword ptr [rdi+13088], 197
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13112]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+4800]
vpermq ymm9 {{k1}} {{z}}, ymmword ptr [rdi+13088], 201
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+13112]{{1to4}}
vpermq ymm2 {{k1}} {{z}}, ymmword ptr [rdi+13120], 197
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13144]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+4832]
vpermq ymm10 {{k1}} {{z}}, ymmword ptr [rdi+13120], 201
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+13144]{{1to4}}
vpermq ymm3 {{k1}} {{z}}, ymmword ptr [rdi+13152], 197
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13176]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+4864]
vpermq ymm11 {{k1}} {{z}}, ymmword ptr [rdi+13152], 201
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+13176]{{1to4}}
vpermq ymm4 {{k1}} {{z}}, ymmword ptr [rdi+13184], 197
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13208]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+4896]
vpermq ymm12 {{k1}} {{z}}, ymmword ptr [rdi+13184], 201
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+13208]{{1to4}}
vpermq ymm5 {{k1}} {{z}}, ymmword ptr [rdi+13216], 197
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13240]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+4928]
vpermq ymm13 {{k1}} {{z}}, ymmword ptr [rdi+13216], 201
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+13240]{{1to4}}
vpermq ymm6 {{k1}} {{z}}, ymmword ptr [rdi+13248], 197
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13272]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+4960]
vpermq ymm14 {{k1}} {{z}}, ymmword ptr [rdi+13248], 201
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+13272]{{1to4}}
vpermq ymm7 {{k1}} {{z}}, ymmword ptr [rdi+13280], 197
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13304]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+4992]
vpermq ymm15 {{k1}} {{z}}, ymmword ptr [rdi+13280], 201
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+13304]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13312], ymm0
vmovdqu64 ymmword ptr [rdi+13344], ymm1
vmovdqu64 ymmword ptr [rdi+13376], ymm2
vmovdqu64 ymmword ptr [rdi+13408], ymm3
vmovdqu64 ymmword ptr [rdi+13440], ymm4
vmovdqu64 ymmword ptr [rdi+13472], ymm5
vmovdqu64 ymmword ptr [rdi+13504], ymm6
vmovdqu64 ymmword ptr [rdi+13536], ymm7
mov eax, 2
kmovw k3, eax
vpbroadcastq ymm0 {{k3}} {{z}}, qword ptr [rdi+13056]
mov eax, 1
kmovw k4, eax
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
mov eax, 8
kmovw k5, eax
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13328]{{1to4}}
mov eax, 6
kmovw k6, eax
vpbroadcastq ymm16, qword ptr [rdi+13312]
vpsllq ymm17, ymm16, 2
vpaddq ymm8 {{k6}}, ymm8, ymm17
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpbroadcastq ymm1 {{k3}} {{z}}, qword ptr [rdi+13088]
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+13344]
vpsllq ymm19, ymm18, 2
vpaddq ymm9 {{k6}}, ymm9, ymm19
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpbroadcastq ymm2 {{k3}} {{z}}, qword ptr [rdi+13120]
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+13376]
vpsllq ymm21, ymm20, 2
vpaddq ymm10 {{k6}}, ymm10, ymm21
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpbroadcastq ymm3 {{k3}} {{z}}, qword ptr [rdi+13152]
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+13408]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k6}}, ymm11, ymm23
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpbroadcastq ymm4 {{k3}} {{z}}, qword ptr [rdi+13184]
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+13440]
vpsllq ymm25, ymm24, 2
vpaddq ymm12 {{k6}}, ymm12, ymm25
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpbroadcastq ymm5 {{k3}} {{z}}, qword ptr [rdi+13216]
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+13472]
vpsllq ymm27, ymm26, 2
vpaddq ymm13 {{k6}}, ymm13, ymm27
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpbroadcastq ymm6 {{k3}} {{z}}, qword ptr [rdi+13248]
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+13504]
vpsllq ymm29, ymm28, 2
vpaddq ymm14 {{k6}}, ymm14, ymm29
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpbroadcastq ymm7 {{k3}} {{z}}, qword ptr [rdi+13280]
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+13536]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k6}}, ymm15, ymm31
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13568], ymm0
vmovdqu64 ymmword ptr [rdi+13600], ymm1
vmovdqu64 ymmword ptr [rdi+13632], ymm2
vmovdqu64 ymmword ptr [rdi+13664], ymm3
vmovdqu64 ymmword ptr [rdi+13696], ymm4
vmovdqu64 ymmword ptr [rdi+13728], ymm5
vmovdqu64 ymmword ptr [rdi+13760], ymm6
vmovdqu64 ymmword ptr [rdi+13792], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+13568]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+13600]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+13632]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+13664]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+13696]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+13728]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+13760]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+13792]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13824], ymm0
vmovdqu64 ymmword ptr [rdi+13856], ymm1
vmovdqu64 ymmword ptr [rdi+13888], ymm2
vmovdqu64 ymmword ptr [rdi+13920], ymm3
vmovdqu64 ymmword ptr [rdi+13952], ymm4
vmovdqu64 ymmword ptr [rdi+13984], ymm5
vmovdqu64 ymmword ptr [rdi+14016], ymm6
vmovdqu64 ymmword ptr [rdi+14048], ymm7
mov r11d, 3
110:
mov eax, 3
kmovw k1, eax
vpermq ymm0 {{k1}} {{z}}, ymmword ptr [rdi+13824], 224
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+13584]{{1to4}}
mov eax, 4
kmovw k2, eax
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13568]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13592]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5024]
vpbroadcastq ymm8 {{k2}} {{z}}, qword ptr [rdi+13568]
mov eax, 1
kmovw k3, eax
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13824]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+13584]{{1to4}}
mov eax, 2
kmovw k4, eax
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+13592]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+5280]
vpermq ymm1 {{k1}} {{z}}, ymmword ptr [rdi+13856], 224
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13600]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13624]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5056]
vpbroadcastq ymm9 {{k2}} {{z}}, qword ptr [rdi+13600]
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13856]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+13624]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+5312]
vpermq ymm2 {{k1}} {{z}}, ymmword ptr [rdi+13888], 224
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13632]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13656]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5088]
vpbroadcastq ymm10 {{k2}} {{z}}, qword ptr [rdi+13632]
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13888]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+13656]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+5344]
vpermq ymm3 {{k1}} {{z}}, ymmword ptr [rdi+13920], 224
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13664]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13688]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5120]
vpbroadcastq ymm11 {{k2}} {{z}}, qword ptr [rdi+13664]
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13920]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+13688]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+5376]
vpermq ymm4 {{k1}} {{z}}, ymmword ptr [rdi+13952], 224
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13696]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13720]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5152]
vpbroadcastq ymm12 {{k2}} {{z}}, qword ptr [rdi+13696]
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13952]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+13720]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+5408]
vpermq ymm5 {{k1}} {{z}}, ymmword ptr [rdi+13984], 224
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13728]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13752]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5184]
vpbroadcastq ymm13 {{k2}} {{z}}, qword ptr [rdi+13728]
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13984]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+13752]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+5440]
vpermq ymm6 {{k1}} {{z}}, ymmword ptr [rdi+14016], 224
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13760]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13784]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5216]
vpbroadcastq ymm14 {{k2}} {{z}}, qword ptr [rdi+13760]
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+14016]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+13784]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+5472]
vpermq ymm7 {{k1}} {{z}}, ymmword ptr [rdi+14048], 224
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13792]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13816]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+5248]
vpbroadcastq ymm15 {{k2}} {{z}}, qword ptr [rdi+13792]
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+14048]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+13816]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+5504]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13312], ymm0
vmovdqu64 ymmword ptr [rdi+13344], ymm1
vmovdqu64 ymmword ptr [rdi+13376], ymm2
vmovdqu64 ymmword ptr [rdi+13408], ymm3
vmovdqu64 ymmword ptr [rdi+13440], ymm4
vmovdqu64 ymmword ptr [rdi+13472], ymm5
vmovdqu64 ymmword ptr [rdi+13504], ymm6
vmovdqu64 ymmword ptr [rdi+13536], ymm7
vpbroadcastq ymm0 {{k4}} {{z}}, qword ptr [rdi+13568]
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k4}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13312]{{1to4}}
mov eax, 8
kmovw k5, eax
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k5}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5536]
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13328]{{1to4}}
mov eax, 6
kmovw k6, eax
vpbroadcastq ymm16, qword ptr [rdi+13312]
vpsllq ymm17, ymm16, 2
vpaddq ymm8 {{k6}}, ymm8, ymm17
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, qword ptr [rdi+13320]{{1to4}}
vpbroadcastq ymm1 {{k4}} {{z}}, qword ptr [rdi+13600]
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k4}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13344]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5568]
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13360]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+13344]
vpsllq ymm19, ymm18, 2
vpaddq ymm9 {{k6}}, ymm9, ymm19
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, qword ptr [rdi+13352]{{1to4}}
vpbroadcastq ymm2 {{k4}} {{z}}, qword ptr [rdi+13632]
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k4}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13376]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5600]
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13392]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+13376]
vpsllq ymm21, ymm20, 2
vpaddq ymm10 {{k6}}, ymm10, ymm21
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, qword ptr [rdi+13384]{{1to4}}
vpbroadcastq ymm3 {{k4}} {{z}}, qword ptr [rdi+13664]
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k4}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13408]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5632]
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13424]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+13408]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k6}}, ymm11, ymm23
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, qword ptr [rdi+13416]{{1to4}}
vpbroadcastq ymm4 {{k4}} {{z}}, qword ptr [rdi+13696]
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k4}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13440]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5664]
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13456]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+13440]
vpsllq ymm25, ymm24, 2
vpaddq ymm12 {{k6}}, ymm12, ymm25
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, qword ptr [rdi+13448]{{1to4}}
vpbroadcastq ymm5 {{k4}} {{z}}, qword ptr [rdi+13728]
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k4}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13472]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5696]
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13488]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+13472]
vpsllq ymm27, ymm26, 2
vpaddq ymm13 {{k6}}, ymm13, ymm27
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, qword ptr [rdi+13480]{{1to4}}
vpbroadcastq ymm6 {{k4}} {{z}}, qword ptr [rdi+13760]
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k4}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13504]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5728]
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13520]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+13504]
vpsllq ymm29, ymm28, 2
vpaddq ymm14 {{k6}}, ymm14, ymm29
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, qword ptr [rdi+13512]{{1to4}}
vpbroadcastq ymm7 {{k4}} {{z}}, qword ptr [rdi+13792]
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k4}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13536]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+5760]
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13552]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+13536]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k6}}, ymm15, ymm31
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, qword ptr [rdi+13544]{{1to4}}
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13568], ymm0
vmovdqu64 ymmword ptr [rdi+13600], ymm1
vmovdqu64 ymmword ptr [rdi+13632], ymm2
vmovdqu64 ymmword ptr [rdi+13664], ymm3
vmovdqu64 ymmword ptr [rdi+13696], ymm4
vmovdqu64 ymmword ptr [rdi+13728], ymm5
vmovdqu64 ymmword ptr [rdi+13760], ymm6
vmovdqu64 ymmword ptr [rdi+13792], ymm7
vpxorq ymm0, ymm0, ymm0
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, qword ptr [rdi+13328]{{1to4}}
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+13568]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpxorq ymm1, ymm1, ymm1
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, qword ptr [rdi+13360]{{1to4}}
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+13600]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpxorq ymm2, ymm2, ymm2
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, qword ptr [rdi+13392]{{1to4}}
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+13632]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpxorq ymm3, ymm3, ymm3
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, qword ptr [rdi+13424]{{1to4}}
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpaddq ymm11 {{k3}}, ymm11, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+13664]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpxorq ymm4, ymm4, ymm4
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, qword ptr [rdi+13456]{{1to4}}
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpaddq ymm12 {{k3}}, ymm12, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+13696]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpxorq ymm5, ymm5, ymm5
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, qword ptr [rdi+13488]{{1to4}}
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpaddq ymm13 {{k3}}, ymm13, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+13728]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpxorq ymm6, ymm6, ymm6
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, qword ptr [rdi+13520]{{1to4}}
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpaddq ymm14 {{k3}}, ymm14, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+13760]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpxorq ymm7, ymm7, ymm7
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, qword ptr [rdi+13552]{{1to4}}
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpaddq ymm15 {{k3}}, ymm15, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+13792]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+13824], ymm0
vmovdqu64 ymmword ptr [rdi+13856], ymm1
vmovdqu64 ymmword ptr [rdi+13888], ymm2
vmovdqu64 ymmword ptr [rdi+13920], ymm3
vmovdqu64 ymmword ptr [rdi+13952], ymm4
vmovdqu64 ymmword ptr [rdi+13984], ymm5
vmovdqu64 ymmword ptr [rdi+14016], ymm6
vmovdqu64 ymmword ptr [rdi+14048], ymm7
sub r11d, 1
jnz 110b
mov eax, 4
kmovw k1, eax
vpbroadcastq ymm0 {{k1}} {{z}}, qword ptr [rdi+13824]
mov eax, 1
kmovw k2, eax
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+13568]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+13576]{{1to4}}
mov eax, 2
kmovw k3, eax
vpbroadcastq ymm16, qword ptr [rdi+6656]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k3}}, ymm0, ymm17
vpsubq ymm0 {{k1}}, ymm0, qword ptr [rdi+13584]{{1to4}}
mov eax, 8
kmovw k4, eax
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+5792]
mov eax, 10
kmovw k5, eax
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+13568], 236
vpbroadcastq ymm18, qword ptr [rdi+6680]
vpsllq ymm19, ymm18, 2
vpaddq ymm8 {{k2}}, ymm8, ymm19
vpbroadcastq ymm20, qword ptr [rdi+11264]
vpsllq ymm21, ymm20, 2
vpaddq ymm8 {{k1}}, ymm8, ymm21
vpbroadcastq ymm1 {{k1}} {{z}}, qword ptr [rdi+13856]
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+13600]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+13608]{{1to4}}
vpbroadcastq ymm22, qword ptr [rdi+6688]
vpsllq ymm23, ymm22, 2
vpaddq ymm1 {{k3}}, ymm1, ymm23
vpsubq ymm1 {{k1}}, ymm1, qword ptr [rdi+13616]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+5824]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+13600], 236
vpbroadcastq ymm24, qword ptr [rdi+6712]
vpsllq ymm25, ymm24, 2
vpaddq ymm9 {{k2}}, ymm9, ymm25
vpbroadcastq ymm26, qword ptr [rdi+11296]
vpsllq ymm27, ymm26, 2
vpaddq ymm9 {{k1}}, ymm9, ymm27
vpbroadcastq ymm2 {{k1}} {{z}}, qword ptr [rdi+13888]
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+13632]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+13640]{{1to4}}
vpbroadcastq ymm28, qword ptr [rdi+6720]
vpsllq ymm29, ymm28, 2
vpaddq ymm2 {{k3}}, ymm2, ymm29
vpsubq ymm2 {{k1}}, ymm2, qword ptr [rdi+13648]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+5856]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+13632], 236
vpbroadcastq ymm30, qword ptr [rdi+6744]
vpsllq ymm31, ymm30, 2
vpaddq ymm10 {{k2}}, ymm10, ymm31
vpbroadcastq ymm16, qword ptr [rdi+11328]
vpsllq ymm17, ymm16, 2
vpaddq ymm10 {{k1}}, ymm10, ymm17
vpbroadcastq ymm3 {{k1}} {{z}}, qword ptr [rdi+13920]
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+13664]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+13672]{{1to4}}
vpbroadcastq ymm18, qword ptr [rdi+6752]
vpsllq ymm19, ymm18, 2
vpaddq ymm3 {{k3}}, ymm3, ymm19
vpsubq ymm3 {{k1}}, ymm3, qword ptr [rdi+13680]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+5888]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+13664], 236
vpbroadcastq ymm20, qword ptr [rdi+6776]
vpsllq ymm21, ymm20, 2
vpaddq ymm11 {{k2}}, ymm11, ymm21
vpbroadcastq ymm22, qword ptr [rdi+11360]
vpsllq ymm23, ymm22, 2
vpaddq ymm11 {{k1}}, ymm11, ymm23
vpbroadcastq ymm4 {{k1}} {{z}}, qword ptr [rdi+13952]
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+13696]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+13704]{{1to4}}
vpbroadcastq ymm24, qword ptr [rdi+6784]
vpsllq ymm25, ymm24, 2
vpaddq ymm4 {{k3}}, ymm4, ymm25
vpsubq ymm4 {{k1}}, ymm4, qword ptr [rdi+13712]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+5920]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+13696], 236
vpbroadcastq ymm26, qword ptr [rdi+6808]
vpsllq ymm27, ymm26, 2
vpaddq ymm12 {{k2}}, ymm12, ymm27
vpbroadcastq ymm28, qword ptr [rdi+11392]
vpsllq ymm29, ymm28, 2
vpaddq ymm12 {{k1}}, ymm12, ymm29
vpbroadcastq ymm5 {{k1}} {{z}}, qword ptr [rdi+13984]
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+13728]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+13736]{{1to4}}
vpbroadcastq ymm30, qword ptr [rdi+6816]
vpsllq ymm31, ymm30, 2
vpaddq ymm5 {{k3}}, ymm5, ymm31
vpsubq ymm5 {{k1}}, ymm5, qword ptr [rdi+13744]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+5952]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+13728], 236
vpbroadcastq ymm16, qword ptr [rdi+6840]
vpsllq ymm17, ymm16, 2
vpaddq ymm13 {{k2}}, ymm13, ymm17
vpbroadcastq ymm18, qword ptr [rdi+11424]
vpsllq ymm19, ymm18, 2
vpaddq ymm13 {{k1}}, ymm13, ymm19
vpbroadcastq ymm6 {{k1}} {{z}}, qword ptr [rdi+14016]
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+13760]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+13768]{{1to4}}
vpbroadcastq ymm20, qword ptr [rdi+6848]
vpsllq ymm21, ymm20, 2
vpaddq ymm6 {{k3}}, ymm6, ymm21
vpsubq ymm6 {{k1}}, ymm6, qword ptr [rdi+13776]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+5984]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+13760], 236
vpbroadcastq ymm22, qword ptr [rdi+6872]
vpsllq ymm23, ymm22, 2
vpaddq ymm14 {{k2}}, ymm14, ymm23
vpbroadcastq ymm24, qword ptr [rdi+11456]
vpsllq ymm25, ymm24, 2
vpaddq ymm14 {{k1}}, ymm14, ymm25
vpbroadcastq ymm7 {{k1}} {{z}}, qword ptr [rdi+14048]
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+13792]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+13800]{{1to4}}
vpbroadcastq ymm26, qword ptr [rdi+6880]
vpsllq ymm27, ymm26, 2
vpaddq ymm7 {{k3}}, ymm7, ymm27
vpsubq ymm7 {{k1}}, ymm7, qword ptr [rdi+13808]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+6016]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+13792], 236
vpbroadcastq ymm28, qword ptr [rdi+6904]
vpsllq ymm29, ymm28, 2
vpaddq ymm15 {{k2}}, ymm15, ymm29
vpbroadcastq ymm30, qword ptr [rdi+11488]
vpsllq ymm31, ymm30, 2
vpaddq ymm15 {{k1}}, ymm15, ymm31
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
vmovdqu64 ymm0 {{k3}} {{z}}, ymmword ptr [rdi+14080]
vpbroadcastq ymm16, qword ptr [rdi+6664]
vpsllq ymm17, ymm16, 2
vpaddq ymm0 {{k2}}, ymm0, ymm17
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+13320]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+6048]
mov eax, 3
kmovw k6, eax
vpermq ymm8 {{k6}} {{z}}, ymmword ptr [rdi+14080], 231
vpsubq ymm8 {{k3}}, ymm8, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+6672]{{1to4}}
vpaddq ymm8 {{k1}}, ymm8, qword ptr [rdi+6672]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+6048]
vmovdqu64 ymm1 {{k3}} {{z}}, ymmword ptr [rdi+14112]
vpbroadcastq ymm18, qword ptr [rdi+6696]
vpsllq ymm19, ymm18, 2
vpaddq ymm1 {{k2}}, ymm1, ymm19
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+13352]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+6080]
vpermq ymm9 {{k6}} {{z}}, ymmword ptr [rdi+14112], 231
vpsubq ymm9 {{k3}}, ymm9, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+6704]{{1to4}}
vpaddq ymm9 {{k1}}, ymm9, qword ptr [rdi+6704]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+6080]
vmovdqu64 ymm2 {{k3}} {{z}}, ymmword ptr [rdi+14144]
vpbroadcastq ymm20, qword ptr [rdi+6728]
vpsllq ymm21, ymm20, 2
vpaddq ymm2 {{k2}}, ymm2, ymm21
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+13384]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+6112]
vpermq ymm10 {{k6}} {{z}}, ymmword ptr [rdi+14144], 231
vpsubq ymm10 {{k3}}, ymm10, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+6736]{{1to4}}
vpaddq ymm10 {{k1}}, ymm10, qword ptr [rdi+6736]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+6112]
vmovdqu64 ymm3 {{k3}} {{z}}, ymmword ptr [rdi+14176]
vpbroadcastq ymm22, qword ptr [rdi+6760]
vpsllq ymm23, ymm22, 2
vpaddq ymm3 {{k2}}, ymm3, ymm23
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+13416]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+6144]
vpermq ymm11 {{k6}} {{z}}, ymmword ptr [rdi+14176], 231
vpsubq ymm11 {{k3}}, ymm11, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+6768]{{1to4}}
vpaddq ymm11 {{k1}}, ymm11, qword ptr [rdi+6768]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+6144]
vmovdqu64 ymm4 {{k3}} {{z}}, ymmword ptr [rdi+14208]
vpbroadcastq ymm24, qword ptr [rdi+6792]
vpsllq ymm25, ymm24, 2
vpaddq ymm4 {{k2}}, ymm4, ymm25
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+13448]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+6176]
vpermq ymm12 {{k6}} {{z}}, ymmword ptr [rdi+14208], 231
vpsubq ymm12 {{k3}}, ymm12, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+6800]{{1to4}}
vpaddq ymm12 {{k1}}, ymm12, qword ptr [rdi+6800]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+6176]
vmovdqu64 ymm5 {{k3}} {{z}}, ymmword ptr [rdi+14240]
vpbroadcastq ymm26, qword ptr [rdi+6824]
vpsllq ymm27, ymm26, 2
vpaddq ymm5 {{k2}}, ymm5, ymm27
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+13480]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+6208]
vpermq ymm13 {{k6}} {{z}}, ymmword ptr [rdi+14240], 231
vpsubq ymm13 {{k3}}, ymm13, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+6832]{{1to4}}
vpaddq ymm13 {{k1}}, ymm13, qword ptr [rdi+6832]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+6208]
vmovdqu64 ymm6 {{k3}} {{z}}, ymmword ptr [rdi+14272]
vpbroadcastq ymm28, qword ptr [rdi+6856]
vpsllq ymm29, ymm28, 2
vpaddq ymm6 {{k2}}, ymm6, ymm29
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+13512]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+6240]
vpermq ymm14 {{k6}} {{z}}, ymmword ptr [rdi+14272], 231
vpsubq ymm14 {{k3}}, ymm14, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+6864]{{1to4}}
vpaddq ymm14 {{k1}}, ymm14, qword ptr [rdi+6864]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+6240]
vmovdqu64 ymm7 {{k3}} {{z}}, ymmword ptr [rdi+14304]
vpbroadcastq ymm30, qword ptr [rdi+6888]
vpsllq ymm31, ymm30, 2
vpaddq ymm7 {{k2}}, ymm7, ymm31
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+13544]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+6272]
vpermq ymm15 {{k6}} {{z}}, ymmword ptr [rdi+14304], 231
vpsubq ymm15 {{k3}}, ymm15, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+6896]{{1to4}}
vpaddq ymm15 {{k1}}, ymm15, qword ptr [rdi+6896]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+6272]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14336], ymm0
vmovdqu64 ymmword ptr [rdi+14368], ymm1
vmovdqu64 ymmword ptr [rdi+14400], ymm2
vmovdqu64 ymmword ptr [rdi+14432], ymm3
vmovdqu64 ymmword ptr [rdi+14464], ymm4
vmovdqu64 ymmword ptr [rdi+14496], ymm5
vmovdqu64 ymmword ptr [rdi+14528], ymm6
vmovdqu64 ymmword ptr [rdi+14560], ymm7
mov eax, 6
kmovw k7, eax
vpermq ymm0 {{k7}} {{z}}, ymmword ptr [rdi+14080], 196
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14096]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm0 {{k4}}, ymm0, qword ptr [rdi+14352]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+3232]
mov eax, 7
kmovw k5, eax
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+14336], 212
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, qword ptr [rdi+14088]{{1to4}}
vpsubq ymm8 {{k4}}, ymm8, qword ptr [rdi+14080]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+6304]
vpermq ymm1 {{k7}} {{z}}, ymmword ptr [rdi+14112], 196
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14128]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm1 {{k4}}, ymm1, qword ptr [rdi+14384]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3264]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+14368], 212
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, qword ptr [rdi+14120]{{1to4}}
vpsubq ymm9 {{k4}}, ymm9, qword ptr [rdi+14112]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+6336]
vpermq ymm2 {{k7}} {{z}}, ymmword ptr [rdi+14144], 196
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14160]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm2 {{k4}}, ymm2, qword ptr [rdi+14416]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3296]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+14400], 212
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, qword ptr [rdi+14152]{{1to4}}
vpsubq ymm10 {{k4}}, ymm10, qword ptr [rdi+14144]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+6368]
vpermq ymm3 {{k7}} {{z}}, ymmword ptr [rdi+14176], 196
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14192]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm3 {{k4}}, ymm3, qword ptr [rdi+14448]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3328]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+14432], 212
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, qword ptr [rdi+14184]{{1to4}}
vpsubq ymm11 {{k4}}, ymm11, qword ptr [rdi+14176]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+6400]
vpermq ymm4 {{k7}} {{z}}, ymmword ptr [rdi+14208], 196
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14224]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm4 {{k4}}, ymm4, qword ptr [rdi+14480]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3360]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+14464], 212
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, qword ptr [rdi+14216]{{1to4}}
vpsubq ymm12 {{k4}}, ymm12, qword ptr [rdi+14208]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+6432]
vpermq ymm5 {{k7}} {{z}}, ymmword ptr [rdi+14240], 196
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14256]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm5 {{k4}}, ymm5, qword ptr [rdi+14512]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3392]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+14496], 212
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, qword ptr [rdi+14248]{{1to4}}
vpsubq ymm13 {{k4}}, ymm13, qword ptr [rdi+14240]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+6464]
vpermq ymm6 {{k7}} {{z}}, ymmword ptr [rdi+14272], 196
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14288]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm6 {{k4}}, ymm6, qword ptr [rdi+14544]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3424]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+14528], 212
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, qword ptr [rdi+14280]{{1to4}}
vpsubq ymm14 {{k4}}, ymm14, qword ptr [rdi+14272]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+6496]
vpermq ymm7 {{k7}} {{z}}, ymmword ptr [rdi+14304], 196
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14320]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm7 {{k4}}, ymm7, qword ptr [rdi+14576]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3456]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+14560], 212
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, qword ptr [rdi+14312]{{1to4}}
vpsubq ymm15 {{k4}}, ymm15, qword ptr [rdi+14304]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+6528]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14592], ymm0
vmovdqu64 ymmword ptr [rdi+14624], ymm1
vmovdqu64 ymmword ptr [rdi+14656], ymm2
vmovdqu64 ymmword ptr [rdi+14688], ymm3
vmovdqu64 ymmword ptr [rdi+14720], ymm4
vmovdqu64 ymmword ptr [rdi+14752], ymm5
vmovdqu64 ymmword ptr [rdi+14784], ymm6
vmovdqu64 ymmword ptr [rdi+14816], ymm7
vpbroadcastq ymm0 {{k3}} {{z}}, qword ptr [rdi+14096]
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14336]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14096]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14616]{{1to4}}
vpaddq ymm0, ymm0, ymmword ptr [r10+2976]
vpermq ymm8 {{k5}} {{z}}, ymmword ptr [rdi+14592], 245
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, qword ptr [rdi+14592]{{1to4}}
vpaddq ymm8, ymm8, ymmword ptr [r10+2976]
vpbroadcastq ymm1 {{k3}} {{z}}, qword ptr [rdi+14128]
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14368]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14128]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14648]{{1to4}}
vpaddq ymm1, ymm1, ymmword ptr [r10+3008]
vpermq ymm9 {{k5}} {{z}}, ymmword ptr [rdi+14624], 245
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, qword ptr [rdi+14624]{{1to4}}
vpaddq ymm9, ymm9, ymmword ptr [r10+3008]
vpbroadcastq ymm2 {{k3}} {{z}}, qword ptr [rdi+14160]
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14400]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14160]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14680]{{1to4}}
vpaddq ymm2, ymm2, ymmword ptr [r10+3040]
vpermq ymm10 {{k5}} {{z}}, ymmword ptr [rdi+14656], 245
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, qword ptr [rdi+14656]{{1to4}}
vpaddq ymm10, ymm10, ymmword ptr [r10+3040]
vpbroadcastq ymm3 {{k3}} {{z}}, qword ptr [rdi+14192]
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14432]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14192]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14712]{{1to4}}
vpaddq ymm3, ymm3, ymmword ptr [r10+3072]
vpermq ymm11 {{k5}} {{z}}, ymmword ptr [rdi+14688], 245
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm11 {{k2}}, ymm11, qword ptr [rdi+14688]{{1to4}}
vpaddq ymm11, ymm11, ymmword ptr [r10+3072]
vpbroadcastq ymm4 {{k3}} {{z}}, qword ptr [rdi+14224]
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14464]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14224]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14744]{{1to4}}
vpaddq ymm4, ymm4, ymmword ptr [r10+3104]
vpermq ymm12 {{k5}} {{z}}, ymmword ptr [rdi+14720], 245
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm12 {{k2}}, ymm12, qword ptr [rdi+14720]{{1to4}}
vpaddq ymm12, ymm12, ymmword ptr [r10+3104]
vpbroadcastq ymm5 {{k3}} {{z}}, qword ptr [rdi+14256]
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14496]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14256]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+14776]{{1to4}}
vpaddq ymm5, ymm5, ymmword ptr [r10+3136]
vpermq ymm13 {{k5}} {{z}}, ymmword ptr [rdi+14752], 245
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm13 {{k2}}, ymm13, qword ptr [rdi+14752]{{1to4}}
vpaddq ymm13, ymm13, ymmword ptr [r10+3136]
vpbroadcastq ymm6 {{k3}} {{z}}, qword ptr [rdi+14288]
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14528]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14288]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+14808]{{1to4}}
vpaddq ymm6, ymm6, ymmword ptr [r10+3168]
vpermq ymm14 {{k5}} {{z}}, ymmword ptr [rdi+14784], 245
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm14 {{k2}}, ymm14, qword ptr [rdi+14784]{{1to4}}
vpaddq ymm14, ymm14, ymmword ptr [r10+3168]
vpbroadcastq ymm7 {{k3}} {{z}}, qword ptr [rdi+14320]
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14560]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14320]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+14840]{{1to4}}
vpaddq ymm7, ymm7, ymmword ptr [r10+3200]
vpermq ymm15 {{k5}} {{z}}, ymmword ptr [rdi+14816], 245
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm15 {{k2}}, ymm15, qword ptr [rdi+14816]{{1to4}}
vpaddq ymm15, ymm15, ymmword ptr [r10+3200]
call {vg_p384_proto_mulk}
vmovdqu64 ymmword ptr [rdi+14080], ymm0
vmovdqu64 ymmword ptr [rdi+14112], ymm1
vmovdqu64 ymmword ptr [rdi+14144], ymm2
vmovdqu64 ymmword ptr [rdi+14176], ymm3
vmovdqu64 ymmword ptr [rdi+14208], ymm4
vmovdqu64 ymmword ptr [rdi+14240], ymm5
vmovdqu64 ymmword ptr [rdi+14272], ymm6
vmovdqu64 ymmword ptr [rdi+14304], ymm7
mov eax, 10
kmovw k6, eax
vpermq ymm0 {{k6}} {{z}}, ymmword ptr [rdi+14080], 160
vpaddq ymm0 {{k2}}, ymm0, qword ptr [rdi+14592]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14600]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, qword ptr [rdi+14608]{{1to4}}
vpsubq ymm0 {{k3}}, ymm0, qword ptr [rdi+14088]{{1to4}}
vpaddq ymm0 {{k1}}, ymm0, qword ptr [rdi+14616]{{1to4}}
vpermq ymm1 {{k6}} {{z}}, ymmword ptr [rdi+14112], 160
vpaddq ymm1 {{k2}}, ymm1, qword ptr [rdi+14624]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14632]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, qword ptr [rdi+14640]{{1to4}}
vpsubq ymm1 {{k3}}, ymm1, qword ptr [rdi+14120]{{1to4}}
vpaddq ymm1 {{k1}}, ymm1, qword ptr [rdi+14648]{{1to4}}
vpermq ymm2 {{k6}} {{z}}, ymmword ptr [rdi+14144], 160
vpaddq ymm2 {{k2}}, ymm2, qword ptr [rdi+14656]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14664]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, qword ptr [rdi+14672]{{1to4}}
vpsubq ymm2 {{k3}}, ymm2, qword ptr [rdi+14152]{{1to4}}
vpaddq ymm2 {{k1}}, ymm2, qword ptr [rdi+14680]{{1to4}}
vpermq ymm3 {{k6}} {{z}}, ymmword ptr [rdi+14176], 160
vpaddq ymm3 {{k2}}, ymm3, qword ptr [rdi+14688]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14696]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, qword ptr [rdi+14704]{{1to4}}
vpsubq ymm3 {{k3}}, ymm3, qword ptr [rdi+14184]{{1to4}}
vpaddq ymm3 {{k1}}, ymm3, qword ptr [rdi+14712]{{1to4}}
vpermq ymm4 {{k6}} {{z}}, ymmword ptr [rdi+14208], 160
vpaddq ymm4 {{k2}}, ymm4, qword ptr [rdi+14720]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14728]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, qword ptr [rdi+14736]{{1to4}}
vpsubq ymm4 {{k3}}, ymm4, qword ptr [rdi+14216]{{1to4}}
vpaddq ymm4 {{k1}}, ymm4, qword ptr [rdi+14744]{{1to4}}
vpermq ymm5 {{k6}} {{z}}, ymmword ptr [rdi+14240], 160
vpaddq ymm5 {{k2}}, ymm5, qword ptr [rdi+14752]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14760]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, qword ptr [rdi+14768]{{1to4}}
vpsubq ymm5 {{k3}}, ymm5, qword ptr [rdi+14248]{{1to4}}
vpaddq ymm5 {{k1}}, ymm5, qword ptr [rdi+14776]{{1to4}}
vpermq ymm6 {{k6}} {{z}}, ymmword ptr [rdi+14272], 160
vpaddq ymm6 {{k2}}, ymm6, qword ptr [rdi+14784]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14792]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, qword ptr [rdi+14800]{{1to4}}
vpsubq ymm6 {{k3}}, ymm6, qword ptr [rdi+14280]{{1to4}}
vpaddq ymm6 {{k1}}, ymm6, qword ptr [rdi+14808]{{1to4}}
vpermq ymm7 {{k6}} {{z}}, ymmword ptr [rdi+14304], 160
vpaddq ymm7 {{k2}}, ymm7, qword ptr [rdi+14816]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14824]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, qword ptr [rdi+14832]{{1to4}}
vpsubq ymm7 {{k3}}, ymm7, qword ptr [rdi+14312]{{1to4}}
vpaddq ymm7 {{k1}}, ymm7, qword ptr [rdi+14840]{{1to4}}
call {vg_p384_proto_car}
vmovdqu64 ymmword ptr [rdi+13056], ymm0
vmovdqu64 ymmword ptr [rdi+13088], ymm1
vmovdqu64 ymmword ptr [rdi+13120], ymm2
vmovdqu64 ymmword ptr [rdi+13152], ymm3
vmovdqu64 ymmword ptr [rdi+13184], ymm4
vmovdqu64 ymmword ptr [rdi+13216], ymm5
vmovdqu64 ymmword ptr [rdi+13248], ymm6
vmovdqu64 ymmword ptr [rdi+13280], ymm7
sub ebx, 4
jns 104b
vpermq ymm0, ymmword ptr [rdi+13056], 244
vpermq ymm1, ymmword ptr [rdi+13088], 244
vpermq ymm2, ymmword ptr [rdi+13120], 244
vpermq ymm3, ymmword ptr [rdi+13152], 244
vpermq ymm4, ymmword ptr [rdi+13184], 244
vpermq ymm5, ymmword ptr [rdi+13216], 244
vpermq ymm6, ymmword ptr [rdi+13248], 244
vpermq ymm7, ymmword ptr [rdi+13280], 244
lea r10, [rdi+3296]
ret
.p2align 6"#,
        vg_p384_proto_mulk = sym crate::ecdh_p384::vg_p384_proto_mulk::vg_p384_proto_mulk,
        vg_p384_proto_plane = sym crate::ecdh_p384::vg_p384_proto_plane::vg_p384_proto_plane,
        vg_p384_proto_sqrk = sym crate::ecdh_p384::vg_p384_proto_sqrk::vg_p384_proto_sqrk,
        vg_p384_proto_car = sym crate::ecdh_p384::vg_p384_proto_car::vg_p384_proto_car,
    )
}
